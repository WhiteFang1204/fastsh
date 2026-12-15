use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::{self, Read};
#[cfg(windows)]
use std::os::windows::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use aho_corasick::AhoCorasick;
use deno_task_shell::{ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use grep_matcher::{Matcher, NoError};
use grep_regex::RegexMatcherBuilder;
use grep_searcher::{
    BinaryDetection, SearcherBuilder, Sink, SinkContext, SinkContextKind, SinkFinish, SinkMatch,
};
use ignore::overrides::{Override, OverrideBuilder};
use ignore::{WalkBuilder, WalkState};

use crate::args::{FlagSpec, ParseOptions, ParsedValue, PosixArgParser};
use crate::encoding::{
    fallback_encoding_from_env_map, file_needs_fallback, for_each_decoded_line,
    for_each_decoded_slice_line, probe_needs_fallback, resolve_encoding_mode, to_grep_encoding,
    EncodingMode, PipeReaderAdapter, FALLBACK_PROBE_BYTES,
};
use crate::workspace_cache::{
    self, CachedFileEntry, DirWatcher, SearchReadResult, TreeBuildGuard, TreeLookup,
};

use super::exec::dispatch_subcommand;
use super::fence::{canonicalize_clean, is_null_device, ExecCtx, PathAccess};
use super::fs_ops::{arg_strings, format_path_display, stdin_is_connected, DisplayPrefix};
use super::ExecStats;

static ACTIVE_WALKS: AtomicUsize = AtomicUsize::new(0);

type CachedByteRecord = (PathBuf, u64, u128, Arc<Vec<u8>>);
type SharedCachedByteRecords = Arc<Mutex<Vec<CachedByteRecord>>>;
type BinaryProbeRecord = (PathBuf, u64, u128);
type SharedBinaryProbeRecords = Arc<Mutex<Vec<BinaryProbeRecord>>>;

struct WalkPermit;
impl WalkPermit {
    fn acquire() -> Self {
        ACTIVE_WALKS.fetch_add(1, Ordering::Relaxed);
        Self
    }
    fn threads(&self) -> usize {
        let cpus = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4);
        let active = ACTIVE_WALKS.load(Ordering::Relaxed).max(1);
        (cpus / active).clamp(1, 16)
    }
}
impl Drop for WalkPermit {
    fn drop(&mut self) {
        ACTIVE_WALKS.fetch_sub(1, Ordering::Relaxed);
    }
}

pub(super) fn is_default_noise_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | "node_modules" | "__pycache__" | ".venv" | ".mypy_cache" | ".pytest_cache"
    )
}

/// Checks whether any root or its ancestor directories contain `.git`, `.gitignore`, or `.ignore`.
pub(super) fn root_has_gitignore(roots: &[PathBuf]) -> bool {
    roots.iter().any(|r| {
        r.ancestors().any(|anc| {
            anc.join(".gitignore").is_file() || anc.join(".git").exists() || anc.join(".ignore").is_file()
        })
    })
}

fn emit_skipped_hint(stats: &ExecStats, skipped: usize, flag_hint: &str) {
    if skipped > 0 {
        stats.meta.lock().hint = Some(format!(
            "{skipped} hidden/ignored skipped (pass {flag_hint} for all)"
        ));
    }
}

fn build_walk(
    roots: &[PathBuf],
    standard_filters: bool,
    hidden: bool,
    no_ignore: bool,
    max_depth: Option<usize>,
    apply_default_noise: bool,
    threads: usize,
) -> WalkBuilder {
    let mut wb = WalkBuilder::new(&roots[0]);
    for r in roots.iter().skip(1) {
        wb.add(r);
    }
    wb.standard_filters(standard_filters)
        .require_git(false)
        .hidden(!hidden)
        .git_ignore(!no_ignore)
        .git_global(!no_ignore)
        .git_exclude(!no_ignore)
        .ignore(!no_ignore)
        .max_depth(max_depth)
        .threads(threads);
    if apply_default_noise {
        let root_set: Vec<PathBuf> = roots.to_vec();
        wb.filter_entry(move |e| {
            if e.depth() > 0 && e.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                let name = e.file_name().to_string_lossy();
                if is_default_noise_dir(&name) && !root_set.iter().any(|r| r == e.path()) {
                    return false;
                }
            }
            true
        });
    }
    wb
}

fn type_extensions(ty: &str) -> &'static [&'static str] {
    match ty {
        "rs" | "rust" => &["rs"],
        "py" | "python" => &["py", "pyi", "pyw"],
        "js" | "javascript" => &["js", "mjs", "cjs", "jsx"],
        "ts" | "typescript" => &["ts", "mts", "cts", "tsx"],
        "go" | "golang" => &["go"],
        "java" => &["java"],
        "kt" | "kotlin" => &["kt", "kts"],
        "rb" | "ruby" => &["rb", "rake", "gemspec"],
        "cs" | "csharp" => &["cs", "csx"],
        "php" => &["php", "phtml"],
        "swift" => &["swift"],
        "zig" => &["zig"],
        "scala" => &["scala", "sc"],
        "dart" => &["dart"],
        "elixir" | "ex" => &["ex", "exs"],
        "perl" | "pl" => &["pl", "pm", "t"],
        "luau" | "lua" => &["luau", "lua"],
        "c" => &["c", "h"],
        "cpp" | "cxx" => &["cpp", "cc", "cxx", "hpp", "hh", "hxx", "h"],
        "json" => &["json", "jsonc", "jsonl"],
        "toml" => &["toml"],
        "xml" => &["xml", "xsd", "xsl", "svg"],
        "sql" => &["sql"],
        "proto" | "protobuf" => &["proto"],
        "vue" => &["vue"],
        "svelte" => &["svelte"],
        "tf" | "terraform" => &["tf", "tfvars"],
        "md" | "markdown" => &["md", "mdx", "markdown"],
        "sh" | "shell" | "bash" => &["sh", "bash", "zsh", "ksh"],
        "ps" | "ps1" | "powershell" => &["ps1", "psm1", "psd1"],
        "yaml" | "yml" => &["yaml", "yml"],
        "html" => &["html", "htm"],
        "css" => &["css", "scss", "sass", "less"],
        _ => &[],
    }
}

fn matches_single_type(ext_lower: &str, t: &str) -> bool {
    let exts = type_extensions(t);
    if exts.is_empty() {
        ext_lower == t
    } else {
        exts.contains(&ext_lower)
    }
}

fn matches_types(ext_lower: &str, types: &[String]) -> bool {
    if types.is_empty() {
        return true;
    }
    let mut has_include = false;
    let mut include_matched = false;
    for raw in types {
        if let Some(excluded) = raw.strip_prefix('!') {
            if matches_single_type(ext_lower, excluded) {
                return false;
            }
        } else {
            has_include = true;
            if !include_matched && matches_single_type(ext_lower, raw) {
                include_matched = true;
            }
        }
    }
    !has_include || include_matched
}

// ============================================================================
// Unified `WorkspaceWalk`
// ============================================================================

pub(crate) struct WalkConfig<'a> {
    pub roots: &'a [PathBuf],
    pub cwd: &'a Path,
    pub standard_filters: bool,
    pub hidden: bool,
    pub no_ignore: bool,
    pub max_depth: Option<usize>,
    pub globs: &'a [String],
    pub types: &'a [String],
}

#[derive(Clone, Debug)]
pub(crate) struct WalkedFile {
    pub abs_path: PathBuf,
    pub rel_path: String,
    pub watched: bool,
}

pub(crate) struct WalkedEntryRef<'a> {
    pub abs_path: &'a Path,
    pub rel_path: std::borrow::Cow<'a, str>,
    pub file_name: &'a str,
    pub ext_lower: &'a str,
    pub is_dir: bool,
    pub is_file: bool,
    pub is_symlink: bool,
    pub watched: bool,
}

impl WalkedEntryRef<'_> {
    fn to_owned_file(&self) -> WalkedFile {
        WalkedFile {
            abs_path: self.abs_path.to_path_buf(),
            rel_path: self.rel_path.as_ref().to_string(),
            watched: self.watched,
        }
    }
}

pub(crate) struct WalkOutcome {
    pub files: Vec<WalkedFile>,
    pub skipped_ignored: usize,
    pub errors: Vec<String>,
    pub aborted: bool,
}

struct VisitOutcome {
    errors: Vec<String>,
    skipped_ignored: usize,
    aborted: bool,
}

pub(crate) struct WorkspaceWalk;

impl WorkspaceWalk {
    pub(crate) fn compile_overrides(base: &Path, globs: &[String]) -> Result<Option<Override>, String> {
        if globs.is_empty() {
            return Ok(None);
        }
        let mut ob = OverrideBuilder::new(base);
        for raw in globs {
            let norm = raw.replace('\\', "/");
            ob.add(&norm)
                .map_err(|e| format!("invalid glob '{raw}': {e}"))?;
        }
        ob.build().map(Some).map_err(|e| format!("invalid glob: {e}"))
    }

    fn override_allows(ov: &Override, abs_path: &Path, is_dir: bool) -> bool {
        if ov.is_empty() {
            return true;
        }
        if ov.matched(abs_path, is_dir).is_ignore() {
            return false;
        }
        if ov.num_ignores() > 0 {
            let base = ov.path();
            let mut cur = abs_path.parent();
            while let Some(p) = cur {
                if !p.starts_with(base) || p == base {
                    break;
                }
                if ov.matched(p, true).is_ignore() {
                    return false;
                }
                cur = p.parent();
            }
        }
        true
    }

    fn count_skipped_root(roots: &[PathBuf], hidden: bool, no_ignore: bool, apply_default_noise: bool) -> usize {
        if hidden || no_ignore || roots.len() != 1 || !roots[0].is_dir() {
            return 0;
        }
        let mut count = 0usize;
        if let Ok(rd) = fs::read_dir(&roots[0]) {
            for ent in rd.flatten() {
                let n = ent.file_name().to_string_lossy().into_owned();
                if n.starts_with('.') || (apply_default_noise && is_default_noise_dir(&n)) {
                    count += 1;
                }
            }
        }
        count
    }

    fn override_base<'a>(roots: &'a [PathBuf], cwd: &'a Path) -> &'a Path {
        if roots.len() == 1 && roots[0].is_dir() {
            &roots[0]
        } else {
            cwd
        }
    }

    /// Unified file/entry collector used by `rg --files`, `fd`, and Phase 2C `outline`.
    pub(crate) fn collect_files(
        cfg: &WalkConfig<'_>,
        ctx: &ExecCtx,
        files_only: bool,
        include_root_dir: bool,
    ) -> Result<WalkOutcome, String> {
        let ov_base = Self::override_base(cfg.roots, cfg.cwd);
        let ov = Self::compile_overrides(ov_base, cfg.globs)?;
        let out_entries: Mutex<Vec<WalkedFile>> = Mutex::new(Vec::new());

        let outcome = Self::visit_entries_parallel(
            cfg,
            ctx,
            ov.as_ref(),
            false,
            files_only,
            include_root_dir,
            Vec::<WalkedFile>::new,
            |local, entry, _bytes| {
                local.push(entry.to_owned_file());
            },
            |mut local| {
                if !local.is_empty() {
                    if let Ok(mut g) = out_entries.lock() {
                        g.append(&mut local);
                    }
                }
            },
        )?;

        let files = out_entries.into_inner().unwrap_or_default();
        Ok(WalkOutcome {
            files,
            skipped_ignored: outcome.skipped_ignored,
            errors: outcome.errors,
            aborted: outcome.aborted,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn visit_entries_parallel<S, Init, Visit, Flush>(
        cfg: &WalkConfig<'_>,
        ctx: &ExecCtx,
        ov: Option<&Override>,
        cache_small_bytes: bool,
        files_only: bool,
        include_root_dir: bool,
        init_worker: Init,
        visit: Visit,
        flush_worker: Flush,
    ) -> Result<VisitOutcome, String>
    where
        S: Send,
        Init: Fn() -> S + Sync,
        Visit: Fn(&mut S, &WalkedEntryRef<'_>, Option<Arc<Vec<u8>>>) + Sync,
        Flush: Fn(S) + Sync,
    {
        if cfg.roots.is_empty() {
            return Ok(VisitOutcome {
                errors: Vec::new(),
                skipped_ignored: 0,
                aborted: false,
            });
        }
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return Ok(VisitOutcome {
                errors: Vec::new(),
                skipped_ignored: 0,
                aborted: true,
            });
        }

        let cache = workspace_cache::global();
        let cache_active = !ctx.stats.ephemeral && cache.is_enabled();
        // Cache eligibility is decoupled from walk filter semantics: with
        // `no_ignore`, `standard_filters` changes nothing about the walk, so
        // `grep` (always hidden+no_ignore) shares the `(hidden=true,
        // no_ignore=true)` tree records with `rg --hidden -u`.
        let cache_filters_ok = cfg.standard_filters || cfg.no_ignore;
        let mut lead_guard: Option<TreeBuildGuard> = None;
        if cache_active && cache_filters_ok && cfg.roots.len() == 1 && cfg.roots[0].is_dir() {
            let hot_tree = if ov.is_none() {
                match cache.get_or_lead_tree(
                    &cfg.roots[0],
                    cfg.hidden,
                    cfg.no_ignore,
                    cfg.max_depth,
                    Some(&ctx.stats.abort_flag),
                ) {
                    TreeLookup::Hit(tree) => Some(tree),
                    TreeLookup::Lead(guard) => {
                        lead_guard = Some(guard);
                        None
                    }
                    TreeLookup::Bypass => None,
                }
            } else {
                cache.get_tree(&cfg.roots[0], cfg.hidden, cfg.no_ignore, cfg.max_depth)
            };
            if let Some(tree) = hot_tree {
                let entries = &tree.entries;
                let tree_root = tree.root.as_path();
                if !entries.is_empty() {
                    const STEAL_CHUNK: usize = 16;
                    let _permit = WalkPermit::acquire();
                    let workers = _permit.threads().min(entries.len()).max(1);
                    let next_idx = AtomicUsize::new(0);
                    // Root-hoisted display formatter resolved ONCE for the entire tree (0 syscalls/entry).
                    let display_prefix = DisplayPrefix::resolve(cfg.cwd, tree_root);
                    std::thread::scope(|s| {
                        for _ in 0..workers {
                            let init_ref = &init_worker;
                            let visit_ref = &visit;
                            let flush_ref = &flush_worker;
                            let next_ref = &next_idx;
                            let display_ref = &display_prefix;
                            s.spawn(move || {
                                let mut state = init_ref();
                                loop {
                                    let start = next_ref.fetch_add(STEAL_CHUNK, Ordering::Relaxed);
                                    if start >= entries.len() {
                                        break;
                                    }
                                    let end = (start + STEAL_CHUNK).min(entries.len());
                                    for e in &entries[start..end] {
                                        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                                            break;
                                        }
                                        if files_only && !e.is_file {
                                            continue;
                                        }
                                        if ctx.root.is_some()
                                            && e.is_symlink
                                            && ctx
                                                .resolve_path(
                                                    cfg.cwd,
                                                    &e.abs_path.to_string_lossy(),
                                                    PathAccess::Read,
                                                )
                                                .is_err()
                                        {
                                            continue;
                                        }
                                        if !matches_types(&e.ext_lower, cfg.types) {
                                            continue;
                                        }
                                        if let Some(ov_ref) = ov {
                                            if !Self::override_allows(ov_ref, &e.abs_path, e.is_dir)
                                            {
                                                continue;
                                            }
                                        }
                                        let rel = if !e.rel_path.is_empty() {
                                            display_ref.format_rel(&e.rel_path)
                                        } else {
                                            display_ref.format_walk_entry(
                                                tree_root,
                                                &e.abs_path,
                                                None,
                                            )
                                        };
                                        let walked = WalkedEntryRef {
                                            abs_path: &e.abs_path,
                                            rel_path: rel,
                                            file_name: &e.file_name,
                                            ext_lower: &e.ext_lower,
                                            is_dir: e.is_dir,
                                            is_file: e.is_file,
                                            is_symlink: e.is_symlink,
                                            watched: true,
                                        };
                                        visit_ref(&mut state, &walked, None);
                                    }
                                    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                                        break;
                                    }
                                }
                                flush_ref(state);
                            });
                        }
                    });
                }
                return Ok(VisitOutcome {
                    errors: Vec::new(),
                    skipped_ignored: tree.skipped_ignored,
                    aborted: ctx.stats.abort_flag.load(Ordering::Relaxed),
                });
            }
        }

        let permit = WalkPermit::acquire();
        let apply_default_noise = cfg.standard_filters && !cfg.no_ignore && !root_has_gitignore(cfg.roots);
        let walk_ticket: Option<(Arc<DirWatcher>, u64)> =
            if cache_active && cache_filters_ok && cfg.roots.len() == 1 && cfg.roots[0].is_dir() {
                cache.begin_watched_walk(&cfg.roots[0])
            } else {
                None
            };
        let (reset_epoch_before, mutation_seq_before) = walk_ticket
            .as_ref()
            .map(|(dw, _)| dw.snapshot_epochs())
            .unwrap_or((0, 0));
        // Only populate the unfiltered `(root, hidden, no_ignore, max_depth)` cache when no glob overrides filter the walk.
        let record_tree = walk_ticket.is_some() && ov.is_none();
        let root_is_canonical = record_tree
            && canonicalize_clean(&cfg.roots[0])
                .is_ok_and(|c| workspace_cache::paths_equal_raw(&cfg.roots[0], &c));
        let saw_reparse_dir = AtomicBool::new(false);
        let collect_small_bytes = cache_small_bytes && record_tree;
        let mut wb = build_walk(
            cfg.roots,
            cfg.standard_filters,
            cfg.hidden,
            cfg.no_ignore,
            cfg.max_depth,
            apply_default_noise,
            permit.threads(),
        );
        if let Some(ov_ref) = ov {
            wb.overrides(ov_ref.clone());
        }

        let collected_tree: Arc<Mutex<Vec<CachedFileEntry>>> = Arc::new(Mutex::new(Vec::new()));
        let collected_bytes: SharedCachedByteRecords = Arc::new(Mutex::new(Vec::new()));
        let collected_binaries: SharedBinaryProbeRecords = Arc::new(Mutex::new(Vec::new()));
        let errors: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
        let base_root = cfg.roots[0].clone();
        let single_root_display: Option<DisplayPrefix> =
            (cfg.roots.len() == 1).then(|| DisplayPrefix::resolve(cfg.cwd, &base_root));

        struct WorkerFlush<'a, S, Flush: Fn(S) + Sync> {
            state: Option<S>,
            flush_fn: &'a Flush,
            local_tree: Vec<CachedFileEntry>,
            local_bytes: Vec<CachedByteRecord>,
            local_bytes_total: usize,
            local_binaries: Vec<BinaryProbeRecord>,
            local_errs: Vec<String>,
            shared_tree: Arc<Mutex<Vec<CachedFileEntry>>>,
            shared_bytes: SharedCachedByteRecords,
            shared_binaries: SharedBinaryProbeRecords,
            shared_errs: Arc<Mutex<Vec<String>>>,
        }
        impl<S, Flush: Fn(S) + Sync> Drop for WorkerFlush<'_, S, Flush> {
            fn drop(&mut self) {
                if let Some(s) = self.state.take() {
                    (self.flush_fn)(s);
                }
                if !self.local_tree.is_empty() {
                    if let Ok(mut g) = self.shared_tree.lock() {
                        g.append(&mut self.local_tree);
                    }
                }
                if !self.local_bytes.is_empty() {
                    if let Ok(mut g) = self.shared_bytes.lock() {
                        g.append(&mut self.local_bytes);
                    }
                }
                if !self.local_binaries.is_empty() {
                    if let Ok(mut g) = self.shared_binaries.lock() {
                        g.append(&mut self.local_binaries);
                    }
                }
                if !self.local_errs.is_empty() {
                    if let Ok(mut g) = self.shared_errs.lock() {
                        g.append(&mut self.local_errs);
                    }
                }
            }
        }

        std::thread::scope(|_scope| {
            wb.build_parallel().run(|| {
                let mut wf = WorkerFlush {
                    state: Some(init_worker()),
                    flush_fn: &flush_worker,
                    local_tree: Vec::new(),
                    local_bytes: Vec::new(),
                    local_bytes_total: 0,
                    local_binaries: Vec::new(),
                    local_errs: Vec::new(),
                    shared_tree: collected_tree.clone(),
                    shared_bytes: collected_bytes.clone(),
                    shared_binaries: collected_binaries.clone(),
                    shared_errs: errors.clone(),
                };
                let visit_ref = &visit;
                let saw_reparse_ref = &saw_reparse_dir;
                let base_root_w = base_root.clone();
                let root_disp_ref = single_root_display.as_ref();

                Box::new(move |entry| {
                    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                        return WalkState::Quit;
                    }
                    let e = match entry {
                        Ok(e) => e,
                        Err(err) => {
                            wf.local_errs.push(err.to_string());
                            return WalkState::Continue;
                        }
                    };
                    if !include_root_dir && e.depth() == 0 && e.file_type().is_some_and(|t| t.is_dir()) {
                        return WalkState::Continue;
                    }
                    if ctx.root.is_some()
                        && e.path_is_symlink()
                        && ctx
                            .resolve_path(cfg.cwd, &e.path().to_string_lossy(), PathAccess::Read)
                            .is_err()
                    {
                        return WalkState::Continue;
                    }
                    let path = e.path();
                    let ft = e.file_type();
                    let is_f = ft.map(|t| t.is_file()).unwrap_or(false);
                    let is_d = ft.map(|t| t.is_dir()).unwrap_or(false);
                    let is_l = ft.map(|t| t.is_symlink()).unwrap_or(false);
                    if record_tree && ((is_d && e.depth() > 0) || is_l) {
                        let is_reparse = is_l
                            || e.path_is_symlink()
                            || e.metadata().is_ok_and(|m| {
                                #[cfg(windows)]
                                {
                                    (m.file_attributes() & 0x0400) != 0
                                }
                                #[cfg(not(windows))]
                                {
                                    let _ = m;
                                    false
                                }
                            });
                        if is_reparse {
                            saw_reparse_ref.store(true, Ordering::Relaxed);
                        }
                    }
                    let file_name = path
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("")
                        .to_string();
                    let ext_lower = if is_f {
                        path.extension()
                            .and_then(|x| x.to_str())
                            .map(|x| x.to_ascii_lowercase())
                            .unwrap_or_default()
                    } else {
                        String::new()
                    };

                    // Preserve files, symlinks, and non-root directories in the cached snapshot.
                    let rel_from_base: Option<String> = if record_tree || root_disp_ref.is_some() {
                        Some(if let Ok(r) = path.strip_prefix(&base_root_w) {
                            let s = r.to_string_lossy();
                            if s.is_empty() {
                                ".".to_string()
                            } else if memchr::memchr(b'\\', s.as_bytes()).is_none() {
                                s.into_owned()
                            } else {
                                s.replace('\\', "/")
                            }
                        } else {
                            format_path_display(&base_root_w, path)
                        })
                    } else {
                        None
                    };
                    if record_tree && (is_f || is_l || (is_d && e.depth() > 0)) {
                        wf.local_tree.push(CachedFileEntry {
                            abs_path: path.to_path_buf(),
                            rel_path: rel_from_base.clone().unwrap_or_default(),
                            file_name: file_name.clone(),
                            ext_lower: ext_lower.clone(),
                            is_dir: is_d,
                            is_file: is_f,
                            is_symlink: is_l,
                        });
                    }
                    if files_only && !is_f {
                        return WalkState::Continue;
                    }
                    if !matches_types(&ext_lower, cfg.types) {
                        return WalkState::Continue;
                    }
                    if let Some(ov_ref) = ov {
                        if !Self::override_allows(ov_ref, path, is_d) {
                            return WalkState::Continue;
                        }
                    }

                    let preloaded = if collect_small_bytes && is_f {
                        if let Some(cached) = cache.probe_raw_watched_bytes(path) {
                            Some(cached)
                        } else {
                            fs::File::open(path).ok().and_then(|mut f| {
                                let m = f.metadata().ok()?;
                                let is_reparse_file = {
                                    #[cfg(windows)]
                                    {
                                        (m.file_attributes() & 0x0400) != 0
                                    }
                                    #[cfg(not(windows))]
                                    {
                                        false
                                    }
                                };
                                let can_cache_entry = !is_l
                                    && !e.path_is_symlink()
                                    && !m.file_type().is_symlink()
                                    && !is_reparse_file
                                    && m.is_file();
                                let (sz, mt) = workspace_cache::metadata_sig(&m);
                                if sz <= workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES as u64 {
                                    let mut bytes = Vec::with_capacity(sz as usize);
                                    std::io::Read::take(
                                        &mut f,
                                        (workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES + 1) as u64,
                                    )
                                    .read_to_end(&mut bytes)
                                    .ok()?;
                                    if bytes.len() > workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES {
                                        return None;
                                    }
                                    let arc_bytes = Arc::new(bytes);
                                    if can_cache_entry {
                                        let sample = &arc_bytes[..arc_bytes.len().min(8192)];
                                        if workspace_cache::is_binary_sample(sample) {
                                            wf.local_binaries.push((path.to_path_buf(), sz, mt));
                                        } else if wf.local_bytes_total < 8 * 1024 * 1024 {
                                            wf.local_bytes_total += arc_bytes.len();
                                            wf.local_bytes.push((
                                                path.to_path_buf(),
                                                sz,
                                                mt,
                                                arc_bytes.clone(),
                                            ));
                                        }
                                    }
                                    Some(arc_bytes)
                                } else {
                                    if can_cache_entry {
                                        let mut probe = [0u8; 8192];
                                        if let Ok(n) = f.read(&mut probe) {
                                            if workspace_cache::is_binary_sample(&probe[..n]) {
                                                wf.local_binaries.push((path.to_path_buf(), sz, mt));
                                            }
                                        }
                                    }
                                    None
                                }
                            })
                        }
                    } else {
                        None
                    };

                    let rel = match (root_disp_ref, rel_from_base.as_deref()) {
                        (Some(dp), Some(r)) => dp.format_rel(r),
                        _ => std::borrow::Cow::Owned(format_path_display(cfg.cwd, path)),
                    };
                    let walked = WalkedEntryRef {
                        abs_path: path,
                        rel_path: rel,
                        file_name: &file_name,
                        ext_lower: &ext_lower,
                        is_dir: is_d,
                        is_file: is_f,
                        is_symlink: is_l,
                        watched: record_tree,
                    };
                    if let Some(ref mut s) = wf.state {
                        visit_ref(s, &walked, preloaded);
                    }
                    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                        WalkState::Quit
                    } else {
                        WalkState::Continue
                    }
                })
            });
        });

        let aborted = ctx.stats.abort_flag.load(Ordering::Relaxed);
        let errs = errors
            .lock()
            .map_err(|_| "lock poisoned".to_string())?
            .clone();
        let skipped_ignored =
            Self::count_skipped_root(cfg.roots, cfg.hidden, cfg.no_ignore, apply_default_noise);

        if let Some((dw, tree_epoch)) =
            walk_ticket.filter(|_| record_tree && errs.is_empty() && !aborted)
        {
            let tree_vec =
                std::mem::take(&mut *collected_tree.lock().unwrap_or_else(|e| e.into_inner()));
            cache.put_tree(
                &cfg.roots[0],
                cfg.hidden,
                cfg.no_ignore,
                cfg.max_depth,
                tree_vec,
                skipped_ignored,
                Some((dw.clone(), tree_epoch)),
            );
            if cache_small_bytes {
                let batch_bytes =
                    std::mem::take(&mut *collected_bytes.lock().unwrap_or_else(|e| e.into_inner()));
                let batch_bins = std::mem::take(
                    &mut *collected_binaries.lock().unwrap_or_else(|e| e.into_inner()),
                );
                let epoch_clean = dw.is_unchanged(reset_epoch_before, mutation_seq_before);
                let can_fast_insert = root_is_canonical && !saw_reparse_dir.load(Ordering::Relaxed);
                if can_fast_insert && epoch_clean {
                    cache.put_watched_walk_bytes_batch(
                        &dw,
                        reset_epoch_before,
                        mutation_seq_before,
                        batch_bytes,
                    );
                    cache.put_watched_walk_binary_batch(
                        &dw,
                        reset_epoch_before,
                        mutation_seq_before,
                        batch_bins,
                    );
                } else if !can_fast_insert || batch_bytes.len() <= 64 {
                    cache.put_file_bytes_batch(batch_bytes);
                    cache.put_binary_batch(batch_bins);
                }
            }
        }
        drop(lead_guard);

        Ok(VisitOutcome {
            errors: errs,
            skipped_ignored,
            aborted,
        })
    }
}

// ============================================================================
// Built-in: `rg` / `grep` (parallel `WorkspaceWalk` + `grep-searcher` + `grep-regex`)
// ============================================================================

pub(super) const RG_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("ignore_case", Some('i'), Some("ignore-case")),
    FlagSpec::flag("smart_case", Some('S'), Some("smart-case")),
    FlagSpec::flag("case_sensitive", Some('s'), Some("case-sensitive")),
    FlagSpec::flag("fixed_strings", Some('F'), Some("fixed-strings")),
    FlagSpec::flag("word_regexp", Some('w'), Some("word-regexp")),
    FlagSpec::flag("invert_match", Some('v'), Some("invert-match")),
    FlagSpec::flag("line_number", Some('n'), Some("line-number")),
    FlagSpec::flag("no_line_number", Some('N'), Some("no-line-number")),
    FlagSpec::flag("files_with_matches", Some('l'), Some("files-with-matches")),
    FlagSpec::flag("count", Some('c'), Some("count")),
    FlagSpec::flag("counts", None, Some("counts")),
    FlagSpec::flag("files", None, Some("files")),
    FlagSpec::flag("quiet", Some('q'), Some("quiet")),
    FlagSpec::flag("only_matching", Some('o'), Some("only-matching")),
    FlagSpec::flag("hidden", Some('.'), Some("hidden")),
    FlagSpec::flag("no_ignore", Some('u'), Some("no-ignore")).with_aliases(&["no-ignore-vcs"]),
    FlagSpec::flag("with_filename", Some('H'), Some("with-filename")),
    FlagSpec::flag("no_filename", Some('h'), Some("no-filename")),
    FlagSpec::flag("no_filename", Some('I'), None),
    FlagSpec::flag("text", Some('a'), Some("text")),
    FlagSpec::flag("recursive", Some('r'), Some("recursive")),
    FlagSpec::flag("recursive", Some('R'), None),
    FlagSpec::flag("extended_regexp", None, Some("extended-regexp")),
    FlagSpec::flag("no_heading", None, Some("no-heading")),
    FlagSpec::opt_str("color", None, Some("color")),
    FlagSpec::str("glob", Some('g'), Some("glob")),
    FlagSpec::str("type", Some('t'), Some("type")),
    FlagSpec::str("type_not", Some('T'), Some("type-not")),
    FlagSpec::u64_range("max_count", Some('m'), Some("max-count"), 0, u64::MAX),
    FlagSpec::usize_range("max_depth", None, Some("max-depth"), 0, usize::MAX),
    FlagSpec::usize_range("before_context", Some('B'), Some("before-context"), 0, usize::MAX),
    FlagSpec::usize_range("after_context", Some('A'), Some("after-context"), 0, usize::MAX),
    FlagSpec::usize_range("context", Some('C'), Some("context"), 0, usize::MAX),
    FlagSpec::str("regexp", Some('e'), Some("regexp")),
    FlagSpec::str("encoding", Some('E'), Some("encoding")),
    FlagSpec::flag("no_messages", None, Some("no-messages")),
];

pub(super) const GREP_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("ignore_case", Some('i'), Some("ignore-case")),
    FlagSpec::flag("smart_case", Some('S'), Some("smart-case")),
    FlagSpec::flag("case_sensitive", Some('s'), Some("case-sensitive")),
    FlagSpec::flag("fixed_strings", Some('F'), Some("fixed-strings")),
    FlagSpec::flag("word_regexp", Some('w'), Some("word-regexp")),
    FlagSpec::flag("invert_match", Some('v'), Some("invert-match")),
    FlagSpec::flag("line_number", Some('n'), Some("line-number")),
    FlagSpec::flag("no_line_number", Some('N'), Some("no-line-number")),
    FlagSpec::flag("files_with_matches", Some('l'), Some("files-with-matches")),
    FlagSpec::flag("count", Some('c'), Some("count")),
    FlagSpec::flag("counts", None, Some("counts")),
    FlagSpec::flag("files", None, Some("files")),
    FlagSpec::flag("quiet", Some('q'), Some("quiet")),
    FlagSpec::flag("only_matching", Some('o'), Some("only-matching")),
    FlagSpec::flag("hidden", Some('.'), Some("hidden")),
    FlagSpec::flag("no_ignore", Some('u'), Some("no-ignore")).with_aliases(&["no-ignore-vcs"]),
    FlagSpec::flag("with_filename", Some('H'), Some("with-filename")),
    FlagSpec::flag("no_filename", Some('h'), Some("no-filename")),
    FlagSpec::flag("ignore_binary", Some('I'), None),
    FlagSpec::flag("text", Some('a'), Some("text")),
    FlagSpec::flag("recursive", Some('r'), Some("recursive")),
    FlagSpec::flag("recursive", Some('R'), None),
    FlagSpec::flag("extended_regexp", Some('E'), Some("extended-regexp")),
    FlagSpec::flag("no_heading", None, Some("no-heading")),
    FlagSpec::opt_str("color", None, Some("color")),
    FlagSpec::str("glob", Some('g'), Some("glob")),
    FlagSpec::str("type", Some('t'), Some("type")),
    FlagSpec::str("type_not", Some('T'), Some("type-not")),
    FlagSpec::u64_range("max_count", Some('m'), Some("max-count"), 0, u64::MAX),
    FlagSpec::usize_range("max_depth", None, Some("max-depth"), 0, usize::MAX),
    FlagSpec::usize_range("before_context", Some('B'), Some("before-context"), 0, usize::MAX),
    FlagSpec::usize_range("after_context", Some('A'), Some("after-context"), 0, usize::MAX),
    FlagSpec::usize_range("context", Some('C'), Some("context"), 0, usize::MAX),
    FlagSpec::str("regexp", Some('e'), Some("regexp")),
    FlagSpec::str("encoding", None, Some("encoding")),
    FlagSpec::flag("no_messages", None, Some("no-messages")),
];

pub(super) struct SearchCommand {
    pub is_rg: bool,
    pub ctx: ExecCtx,
}

impl ShellCommand for SearchCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let is_rg = self.is_rg;
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env = context.state.env_vars().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let has_stdin = stdin_is_connected(&context.stdin);
            let mut stdin = context.stdin;

            let code = tokio::task::spawn_blocking(move || {
                match run_search_sync(
                    is_rg,
                    &args,
                    &cwd,
                    has_stdin,
                    Some(&mut stdin),
                    Some(&env),
                    &ctx,
                ) {
                    Ok((code, out, err)) => {
                        if !out.is_empty() {
                            let _ = stdout.write_all(out.as_bytes());
                        }
                        if !err.is_empty() {
                            let _ = stderr.write_all(err.as_bytes());
                        }
                        code
                    }
                    Err((code, err)) => {
                        let _ = stderr.write_line(&err);
                        code
                    }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

struct SearchSink<'a> {
    matcher: &'a grep_regex::RegexMatcher,
    prefix_name: Option<&'a str>,
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    line_nums: bool,
    out: &'a mut String,
    count: u64,
    found_any: Option<&'a AtomicBool>,
    abort_flag: Option<&'a AtomicBool>,
    binary_offset: Option<u64>,
}

fn trim_crlf_bytes(mut s: &[u8]) -> &[u8] {
    while s.last().is_some_and(|&b| b == b'\n' || b == b'\r') {
        s = &s[..s.len() - 1];
    }
    s
}

impl Sink for SearchSink<'_> {
    type Error = io::Error;

    fn matched(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        mat: &SinkMatch<'_>,
    ) -> Result<bool, Self::Error> {
        if self.abort_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
            return Ok(false);
        }
        self.count += 1;
        if let Some(flag) = self.found_any {
            flag.store(true, Ordering::Relaxed);
        }
        if self.quiet || self.files_with_matches {
            return Ok(false);
        }
        if self.count_only {
            return Ok(true);
        }
        let line_bytes = trim_crlf_bytes(mat.bytes());
        let lnum = mat.line_number().unwrap_or(0);
        if self.only_matching && !self.invert_match {
            let _ = self.matcher.find_iter(line_bytes, |m| {
                let snip = String::from_utf8_lossy(&line_bytes[m.start()..m.end()]);
                let _ = match (self.prefix_name, self.line_nums) {
                    (Some(p), true) => writeln!(self.out, "{p}:{lnum}:{snip}"),
                    (Some(p), false) => writeln!(self.out, "{p}:{snip}"),
                    (None, true) => writeln!(self.out, "{lnum}:{snip}"),
                    (None, false) => writeln!(self.out, "{snip}"),
                };
                true
            });
        } else {
            let text = String::from_utf8_lossy(line_bytes);
            let _ = match (self.prefix_name, self.line_nums) {
                (Some(p), true) => writeln!(self.out, "{p}:{lnum}:{text}"),
                (Some(p), false) => writeln!(self.out, "{p}:{text}"),
                (None, true) => writeln!(self.out, "{lnum}:{text}"),
                (None, false) => writeln!(self.out, "{text}"),
            };
        }
        Ok(true)
    }

    fn context(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        ctx: &SinkContext<'_>,
    ) -> Result<bool, Self::Error> {
        if self.quiet || self.count_only || self.files_with_matches || self.only_matching {
            return Ok(true);
        }
        if !matches!(ctx.kind(), SinkContextKind::Before | SinkContextKind::After) {
            return Ok(true);
        }
        let line_bytes = trim_crlf_bytes(ctx.bytes());
        let text = String::from_utf8_lossy(line_bytes);
        let lnum = ctx.line_number().unwrap_or(0);
        let _ = match (self.prefix_name, self.line_nums) {
            (Some(p), true) => writeln!(self.out, "{p}-{lnum}-{text}"),
            (Some(p), false) => writeln!(self.out, "{p}-{text}"),
            (None, true) => writeln!(self.out, "{lnum}-{text}"),
            (None, false) => writeln!(self.out, "{text}"),
        };
        Ok(true)
    }

    fn context_break(&mut self, _searcher: &grep_searcher::Searcher) -> Result<bool, Self::Error> {
        if !self.quiet
            && !self.count_only
            && !self.files_with_matches
            && !self.only_matching
            && !self.out.is_empty()
        {
            self.out.push_str("--\n");
        }
        Ok(true)
    }

    fn finish(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        finish: &SinkFinish,
    ) -> Result<(), Self::Error> {
        self.binary_offset = finish.binary_byte_offset();
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn search_slice_matches(
    searcher: &mut grep_searcher::Searcher,
    matcher: &grep_regex::RegexMatcher,
    buf: &[u8],
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    line_nums: bool,
    prefix_name: Option<&str>,
) -> Result<(u64, String, Option<u64>), String> {
    let mut out = String::new();
    let mut sink = SearchSink {
        matcher,
        prefix_name,
        invert_match,
        only_matching,
        quiet,
        count_only,
        files_with_matches,
        line_nums,
        out: &mut out,
        count: 0,
        found_any: None,
        abort_flag: None,
        binary_offset: None,
    };
    searcher
        .search_slice(matcher, buf, &mut sink)
        .map_err(|e| format!("search error: {e}"))?;
    let count = sink.count;
    let binary_offset = sink.binary_offset;
    Ok((count, out, binary_offset))
}

fn build_searcher(
    bin_det: BinaryDetection,
    invert_match: bool,
    before_ctx: usize,
    after_ctx: usize,
    max_count: Option<u64>,
    grep_encoding: Option<grep_searcher::Encoding>,
    bom_sniffing: bool,
) -> grep_searcher::Searcher {
    let mut b = SearcherBuilder::new();
    b.binary_detection(bin_det)
        .line_terminator(grep_matcher::LineTerminator::crlf())
        .line_number(true)
        .invert_match(invert_match)
        .before_context(before_ctx)
        .after_context(after_ctx)
        .max_matches(max_count)
        .bom_sniffing(bom_sniffing);
    if grep_encoding.is_some() {
        b.encoding(grep_encoding);
    }
    b.build()
}

fn format_count_line(display: &str, count: u64, show_prefix: bool) -> String {
    if show_prefix {
        format!("{display}:{count}\n")
    } else {
        format!("{count}\n")
    }
}

/// Translates a POSIX basic regular expression (GNU `grep` default syntax)
/// into the extended syntax the Rust regex engine speaks: in BRE, `\(`, `\)`,
/// `\{`, `\}`, `\|`, `\+`, `\?` are operators while the bare characters are
/// literals, so the two forms swap. Bracket expressions pass through
/// verbatim; POSIX classes inside them (`[:alpha:]`, `[=a=]`, `[.-.]`) are
/// copied whole so their `]` never closes the outer bracket early.
fn basic_regex_to_rust(pattern: &str) -> String {
    const OPERATORS: &str = "(){}+?|";

    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len() + 8);
    let mut i = 0usize;
    // `*` is literal at the start of a BRE (or of a group / alternative).
    let mut at_expr_start = true;
    while i < chars.len() {
        let ch = chars[i];
        match ch {
            '\\' => {
                i += 1;
                let Some(&escaped) = chars.get(i) else {
                    out.push_str("\\\\");
                    break;
                };
                i += 1;
                if !OPERATORS.contains(escaped) {
                    out.push('\\');
                }
                out.push(escaped);
                // Rust escapes like `\p{Greek}` / `\x{41}` carry braces that are
                // not interval quantifiers: copy their body verbatim.
                if matches!(escaped, 'p' | 'P' | 'x' | 'u' | 'U') && chars.get(i) == Some(&'{') {
                    while let Some(&c) = chars.get(i) {
                        out.push(c);
                        i += 1;
                        if c == '}' {
                            break;
                        }
                    }
                }
                at_expr_start = matches!(escaped, '(' | '|');
            }
            '[' => {
                out.push('[');
                i += 1;
                if chars.get(i) == Some(&'^') {
                    out.push('^');
                    i += 1;
                }
                // A leading `]` is a literal member of the class.
                if chars.get(i) == Some(&']') {
                    out.push(']');
                    i += 1;
                }
                while let Some(&c) = chars.get(i) {
                    if c == '[' && matches!(chars.get(i + 1), Some(':' | '=' | '.')) {
                        let delim = chars[i + 1];
                        let close = (i + 2..chars.len().saturating_sub(1))
                            .find(|&j| chars[j] == delim && chars[j + 1] == ']');
                        if let Some(end) = close {
                            out.extend(&chars[i..end + 2]);
                            i = end + 2;
                            continue;
                        }
                    }
                    if c == '\\' {
                        // Keep Rust escape semantics inside classes (`[\t\]]`).
                        out.push('\\');
                        i += 1;
                        if let Some(&n) = chars.get(i) {
                            out.push(n);
                            i += 1;
                        }
                        continue;
                    }
                    if c == '[' {
                        // A literal `[` inside a class must not open a nested set in Rust.
                        out.push_str("\\[");
                        i += 1;
                        continue;
                    }
                    out.push(c);
                    i += 1;
                    if c == ']' {
                        break;
                    }
                }
                at_expr_start = false;
            }
            '*' if at_expr_start => {
                out.push_str("\\*");
                i += 1;
                at_expr_start = false;
            }
            _ => {
                if OPERATORS.contains(ch) {
                    out.push('\\');
                }
                out.push(ch);
                i += 1;
                at_expr_start = ch == '^' && out.len() == 1;
            }
        }
    }
    out
}

fn search_exit_code(found: bool, quiet: bool, had_error: bool) -> i32 {
    if had_error && !(quiet && found) {
        2
    } else {
        i32::from(!found)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CaseMode {
    Sensitive,
    Insensitive,
    Smart,
}

impl CaseMode {
    fn apply(self, builder: &mut RegexMatcherBuilder) {
        match self {
            Self::Sensitive => {}
            Self::Insensitive => {
                builder.case_insensitive(true);
            }
            Self::Smart => {
                builder.case_smart(true);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn search_one_file(
    path: &Path,
    display: &str,
    preloaded_bytes: Option<Arc<Vec<u8>>>,
    is_explicit: bool,
    watched: bool,
    matcher: &grep_regex::RegexMatcher,
    active_searcher: &mut grep_searcher::Searcher,
    fallback_searcher: Option<&mut grep_searcher::Searcher>,
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    show_prefix: bool,
    line_nums: bool,
    text_mode: bool,
    encoding_mode: EncodingMode,
    fallback_enc: Option<&'static encoding_rs::Encoding>,
    found_any: &AtomicBool,
    abort_flag: &AtomicBool,
    emit_zero_counts: bool,
) -> Result<Option<String>, io::Error> {
    let mut file_out = String::new();
    let prefix_opt = if show_prefix { Some(display) } else { None };
    // GNU `grep -c` prints `0` / `file:0` for files without matches; `rg -c`
    // omits them. `-l` and `-q` take precedence over `-c`.
    let zero_count_line = || -> Option<String> {
        (emit_zero_counts && count_only && !files_with_matches && !quiet)
            .then(|| format_count_line(display, 0, show_prefix))
    };
    let mut sink = SearchSink {
        matcher,
        prefix_name: prefix_opt,
        invert_match,
        only_matching,
        quiet,
        count_only,
        files_with_matches,
        line_nums,
        out: &mut file_out,
        count: 0,
        found_any: Some(found_any),
        abort_flag: Some(abort_flag),
        binary_offset: None,
    };

    let bytes_opt = if let Some(b) = preloaded_bytes {
        Some(b)
    } else if watched {
        match workspace_cache::global().read_or_probe_for_search(path, text_mode)? {
            SearchReadResult::SkipBinary => return Ok(None),
            SearchReadResult::Bytes(b) => Some(b),
            SearchReadResult::StreamFromDisk => None,
        }
    } else {
        None
    };

    if let Some(bytes) = bytes_opt {
        let use_fb = encoding_mode == EncodingMode::Auto
            && fallback_enc.is_some_and(|fb| {
                probe_needs_fallback(
                    &bytes[..bytes.len().min(FALLBACK_PROBE_BYTES)],
                    bytes.len() <= FALLBACK_PROBE_BYTES,
                    fb,
                    text_mode,
                )
            });
        let can_fast_reject = !is_explicit
            && !invert_match
            && !use_fb
            && !matches!(encoding_mode, EncodingMode::Explicit(_))
            && !bytes.starts_with(b"\xEF\xBB\xBF")
            && !(encoding_mode.bom_sniffing()
                && (bytes.starts_with(b"\xFF\xFE") || bytes.starts_with(b"\xFE\xFF")));
        if can_fast_reject && !matcher.is_match(&bytes).unwrap_or(true) {
            return Ok(zero_count_line());
        }
        let s = if use_fb {
            fallback_searcher.unwrap_or(active_searcher)
        } else {
            active_searcher
        };
        s.search_slice(matcher, &bytes, &mut sink)?;
    } else {
        let use_fb = encoding_mode == EncodingMode::Auto
            && fallback_enc.is_some_and(|fb| file_needs_fallback(path, fb, text_mode));
        let s = if use_fb {
            fallback_searcher.unwrap_or(active_searcher)
        } else {
            active_searcher
        };
        s.search_path(matcher, path, &mut sink)?;
    }

    let count = sink.count;
    let binary_offset = sink.binary_offset;
    if count == 0 {
        return Ok(zero_count_line());
    }
    if count > 0 {
        if files_with_matches {
            file_out = format!("{display}\n");
        } else if count_only {
            file_out = format_count_line(display, count, show_prefix);
        } else if !text_mode && is_explicit {
            if let Some(off) = binary_offset {
                file_out = if show_prefix {
                    format!("{display}: binary file matches (found \"\\0\" byte around offset {off})\n")
                } else {
                    format!("binary file matches (found \"\\0\" byte around offset {off})\n")
                };
            }
        }
        if !file_out.is_empty() {
            return Ok(Some(file_out));
        }
    }
    Ok(None)
}

pub(super) fn run_search_sync(
    is_rg: bool,
    args: &[String],
    cwd: &Path,
    has_stdin: bool,
    stdin: Option<&mut ShellPipeReader>,
    env: Option<&HashMap<OsString, OsString>>,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), (i32, String)> {
    let stats = &ctx.stats;
    let cmd_name = if is_rg { "rg" } else { "grep" };
    let specs = if is_rg { RG_FLAGS } else { GREP_FLAGS };
    let parsed = PosixArgParser::parse(cmd_name, specs, args, ParseOptions::default())
        .map_err(|e| (2, e))?;

    let case_mode = match parsed.last_of(&["ignore_case", "case_sensitive", "smart_case"]) {
        Some("ignore_case") => CaseMode::Insensitive,
        Some("smart_case") => CaseMode::Smart,
        _ => CaseMode::Sensitive,
    };
    let fixed_strings = parsed.has("fixed_strings");
    // GNU `grep` defaults to POSIX basic regex syntax (`-G`); `-E`, `-F`,
    // and `rg` keep extended / literal syntax untouched.
    let basic_regexp = !is_rg && !fixed_strings && !parsed.has("extended_regexp");
    let word_regexp = parsed.has("word_regexp");
    let invert_match = parsed.has("invert_match");
    let show_line_numbers = match parsed.last_of(&["line_number", "no_line_number"]) {
        Some("line_number") => Some(true),
        Some("no_line_number") => Some(false),
        _ => None,
    };
    let files_with_matches = parsed.has("files_with_matches");
    let count_only = parsed.has("count");
    let per_pattern_counts = parsed.has("counts");
    let files_mode = parsed.has("files");
    let quiet = parsed.has("quiet");
    let no_messages = parsed.has("no_messages");
    let only_matching = parsed.has("only_matching");
    let text_mode = parsed.last_of(&["text", "ignore_binary"]) == Some("text");
    let encoding_mode = if let Some(enc_name) = parsed.last_str("encoding") {
        resolve_encoding_mode(enc_name).map_err(|e| (2, format!("{cmd_name}: {e}")))?
    } else {
        EncodingMode::Auto
    };
    let hidden = if is_rg {
        parsed.has("hidden")
    } else {
        true
    };
    let no_ignore = if is_rg {
        parsed.has("no_ignore")
    } else {
        true
    };
    let force_heading = match parsed.last_of(&["with_filename", "no_filename"]) {
        Some("with_filename") => Some(true),
        Some("no_filename") => Some(false),
        _ => None,
    };
    let max_count = parsed.last_u64("max_count");
    let max_depth = parsed.last_usize("max_depth");
    let mut before_ctx: usize = 0;
    let mut after_ctx: usize = 0;
    for (id, val) in parsed.occurrences() {
        match (id, val) {
            ("before_context", ParsedValue::Usize(n)) => before_ctx = *n,
            ("after_context", ParsedValue::Usize(n)) => after_ctx = *n,
            ("context", ParsedValue::Usize(n)) => {
                before_ctx = *n;
                after_ctx = *n;
            }
            _ => {}
        }
    }
    let globs: Vec<String> = parsed.strs("glob").into_iter().map(str::to_string).collect();
    let mut types: Vec<String> = parsed
        .strs("type")
        .into_iter()
        .map(|t| t.to_ascii_lowercase())
        .collect();
    for t in parsed.strs("type_not") {
        types.push(format!("!{}", t.to_ascii_lowercase()));
    }
    let mut patterns: Vec<String> = parsed
        .strs("regexp")
        .into_iter()
        .map(str::to_string)
        .collect();
    let positional = parsed.into_positionals();

    let mut pos_iter = positional.into_iter();
    if !files_mode && patterns.is_empty() {
        let pat = pos_iter
            .next()
            .ok_or_else(|| (2, format!("{cmd_name}: missing search pattern")))?;
        patterns.push(pat);
    }
    let translated_patterns: Vec<String>;
    let matcher_patterns: &[String] = if basic_regexp {
        translated_patterns = patterns.iter().map(|p| basic_regex_to_rust(p)).collect();
        &translated_patterns
    } else {
        &patterns
    };
    let path_args: Vec<String> = pos_iter.collect();
    // `/dev/null` / `NUL` operands are virtual empty files: never resolved
    // against cwd/`--root` (which would report `No such file`) and never walked.
    let (null_operands, real_path_args): (Vec<String>, Vec<String>) = path_args
        .iter()
        .cloned()
        .partition(|p| is_null_device(p));

    let path_error_code = if is_rg { 2 } else { 1 };
    if files_mode {
        let roots: Vec<PathBuf> = if path_args.is_empty() {
            vec![ctx
                .resolve_path(cwd, ".", PathAccess::Read)
                .map_err(|m| (path_error_code, m))?]
        } else {
            path_args
                .iter()
                .map(|p| {
                    ctx.resolve_path(cwd, p, PathAccess::Read)
                        .map_err(|m| (path_error_code, m))
                })
                .collect::<Result<Vec<_>, _>>()?
        }
        .into_iter()
        .map(|p| if p.is_dir() { canonicalize_clean(&p).unwrap_or(p) } else { p })
        .collect();
        return run_rg_files(&roots, cwd, hidden, no_ignore, max_depth, &globs, &types, ctx);
    }

    let roots: Vec<PathBuf> = if path_args.is_empty() && has_stdin {
        Vec::new()
    } else if path_args.is_empty() {
        vec![ctx
            .resolve_path(cwd, ".", PathAccess::Read)
            .map_err(|m| (path_error_code, m))?]
    } else {
        real_path_args
            .iter()
            .map(|p| {
                ctx.resolve_path(cwd, p, PathAccess::Read)
                    .map_err(|m| (path_error_code, m))
            })
            .collect::<Result<Vec<_>, _>>()?
    }
    .into_iter()
    .map(|p| if p.is_dir() { canonicalize_clean(&p).unwrap_or(p) } else { p })
    .collect();

    let fallback_enc = if encoding_mode == EncodingMode::Auto {
        fallback_encoding_from_env_map(env)
    } else {
        None
    };

    if per_pattern_counts {
        return run_rg_counts(
            cwd,
            &roots,
            &patterns,
            matcher_patterns,
            fixed_strings,
            case_mode,
            word_regexp,
            hidden,
            no_ignore,
            text_mode,
            encoding_mode,
            fallback_enc,
            no_messages,
            max_depth,
            &globs,
            &types,
            has_stdin && path_args.is_empty(),
            stdin,
            ctx,
        );
    }

    let mut builder = RegexMatcherBuilder::new();
    builder.fixed_strings(fixed_strings);
    builder.crlf(true);
    // Enable `(?m)` so `^` and `$` match every line boundary rather than whole-buffer ends.
    builder.multi_line(true);
    case_mode.apply(&mut builder);
    if word_regexp {
        builder.word(true);
    }
    let matcher = builder
        .build_many(matcher_patterns)
        .map_err(|e| (2, format!("{cmd_name}: invalid pattern: {e}")))?;

    let explicit_grep_enc = match encoding_mode {
        EncodingMode::Explicit(enc) => to_grep_encoding(enc),
        EncodingMode::Auto | EncodingMode::None => None,
    };
    let bom_sniffing = encoding_mode.bom_sniffing();

    // Piped stdin search when no path arguments are given and stdin is connected
    if path_args.is_empty() && has_stdin {
        let mut buf = Vec::new();
        if let Some(stdin) = stdin {
            stdin
                .clone()
                .pipe_to(&mut buf)
                .map_err(|e| (2, format!("{cmd_name}: stdin read error: {e}")))?;
        }
        let line_nums = show_line_numbers.unwrap_or(false);
        let bin_det = if text_mode {
            BinaryDetection::none()
        } else {
            BinaryDetection::convert(b'\x00')
        };
        let use_fb = encoding_mode == EncodingMode::Auto
            && fallback_enc.is_some_and(|fb| {
                probe_needs_fallback(
                    &buf[..buf.len().min(FALLBACK_PROBE_BYTES)],
                    buf.len() <= FALLBACK_PROBE_BYTES,
                    fb,
                    text_mode,
                )
            });
        let searcher_enc = if use_fb {
            fallback_enc.and_then(to_grep_encoding)
        } else {
            explicit_grep_enc
        };
        let mut searcher = build_searcher(
            bin_det,
            invert_match,
            before_ctx,
            after_ctx,
            max_count,
            searcher_enc,
            if use_fb { false } else { bom_sniffing },
        );
        let (match_count, mut out, binary_offset) = search_slice_matches(
            &mut searcher,
            &matcher,
            &buf,
            invert_match,
            only_matching,
            quiet,
            count_only,
            files_with_matches,
            line_nums,
            None,
        )
        .map_err(|e| (2, format!("{cmd_name}: {e}")))?;
        if quiet {
            return Ok((if match_count > 0 { 0 } else { 1 }, String::new(), String::new()));
        }
        if files_with_matches && match_count > 0 {
            out = "(standard input)\n".to_string();
        } else if count_only {
            out = format!("{match_count}\n");
        } else if !text_mode && match_count > 0 {
            if let Some(off) = binary_offset {
                out = format!("binary file matches (found \"\\0\" byte around offset {off})\n");
            }
        }
        return Ok((if match_count > 0 { 0 } else { 1 }, out, String::new()));
    }

    if !is_rg && path_args.is_empty() {
        return Err((2, "grep: no input paths or stdin provided".to_string()));
    }

    let single_file = roots.len() + null_operands.len() == 1
        && roots.first().is_none_or(|r| r.is_file());
    let show_prefix = force_heading.unwrap_or(!single_file);
    let line_nums = show_line_numbers.unwrap_or(is_rg);

    let walk_cfg = WalkConfig {
        roots: &roots,
        cwd,
        standard_filters: is_rg,
        hidden,
        no_ignore,
        max_depth,
        globs: &globs,
        types: &types,
    };
    let ov_base = WorkspaceWalk::override_base(&roots, cwd);
    let ov = WorkspaceWalk::compile_overrides(ov_base, &globs).map_err(|e| (2, e))?;

    let results: Mutex<Vec<(String, String)>> = Mutex::new(Vec::new());
    let search_errors: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let found_any = AtomicBool::new(false);
    let explicit_files: HashSet<PathBuf> = roots.iter().filter(|r| r.is_file()).cloned().collect();

    struct SearchWorkerState {
        local: Vec<(String, String)>,
        local_errs: Vec<String>,
        walk_searcher: grep_searcher::Searcher,
        explicit_searcher: Option<grep_searcher::Searcher>,
        fallback_walk_searcher: Option<grep_searcher::Searcher>,
    }

    let visit_outcome = WorkspaceWalk::visit_entries_parallel(
        &walk_cfg,
        ctx,
        ov.as_ref(),
        !quiet,
        true,
        true,
        || {
            let walk_bin_det = if text_mode {
                BinaryDetection::none()
            } else {
                BinaryDetection::quit(b'\x00')
            };
            let walk_searcher = build_searcher(
                walk_bin_det.clone(),
                invert_match,
                before_ctx,
                after_ctx,
                max_count,
                explicit_grep_enc.clone(),
                bom_sniffing,
            );
            let explicit_searcher = if !text_mode && !explicit_files.is_empty() {
                Some(build_searcher(
                    BinaryDetection::convert(b'\x00'),
                    invert_match,
                    before_ctx,
                    after_ctx,
                    max_count,
                    explicit_grep_enc.clone(),
                    bom_sniffing,
                ))
            } else {
                None
            };
            let fallback_walk_searcher = if encoding_mode == EncodingMode::Auto {
                fallback_enc.and_then(to_grep_encoding).map(|ge| {
                    build_searcher(
                        walk_bin_det,
                        invert_match,
                        before_ctx,
                        after_ctx,
                        max_count,
                        Some(ge),
                        false,
                    )
                })
            } else {
                None
            };
            SearchWorkerState {
                local: Vec::new(),
                local_errs: Vec::new(),
                walk_searcher,
                explicit_searcher,
                fallback_walk_searcher,
            }
        },
        |ws, entry, preloaded| {
            if quiet && found_any.load(Ordering::Relaxed) {
                return;
            }
            let is_explicit = explicit_files.contains(entry.abs_path);
            let active_searcher = if !text_mode && is_explicit {
                ws.explicit_searcher.as_mut().unwrap_or(&mut ws.walk_searcher)
            } else {
                &mut ws.walk_searcher
            };
            match search_one_file(
                entry.abs_path,
                &entry.rel_path,
                preloaded,
                is_explicit,
                entry.watched,
                &matcher,
                active_searcher,
                ws.fallback_walk_searcher.as_mut(),
                invert_match,
                only_matching,
                quiet,
                count_only,
                files_with_matches,
                show_prefix,
                line_nums,
                text_mode,
                encoding_mode,
                fallback_enc,
                &found_any,
                &stats.abort_flag,
                !is_rg,
            ) {
                Ok(Some(chunk)) => ws.local.push((entry.rel_path.to_string(), chunk)),
                Ok(None) => {}
                Err(err) => {
                    // GNU grep reports unreadable files too (exit 2 unless a
                    // match was found under `-q`).
                    ws.local_errs
                        .push(format!("{cmd_name}: {}: {err}\n", entry.rel_path));
                }
            }
        },
        |mut ws| {
            if !ws.local.is_empty() {
                if let Ok(mut g) = results.lock() {
                    g.append(&mut ws.local);
                }
            }
            if !ws.local_errs.is_empty() {
                if let Ok(mut g) = search_errors.lock() {
                    g.append(&mut ws.local_errs);
                }
            }
        },
    )
    .map_err(|e| (2, e))?;

    if visit_outcome.aborted || stats.abort_flag.load(Ordering::Relaxed) {
        return Ok((124, String::new(), String::new()));
    }

    let mut err_out = String::new();
    let mut had_io_error = !visit_outcome.errors.is_empty();
    for e in visit_outcome.errors {
        if !no_messages {
            err_out.push_str(&format!("{cmd_name}: {e}\n"));
        }
    }
    if let Ok(g) = search_errors.lock() {
        if !g.is_empty() {
            had_io_error = true;
            if !no_messages {
                for e in g.iter() {
                    err_out.push_str(e);
                }
            }
        }
    }
    // Real I/O errors (missing file, unreadable path) exit 2 for both grep
    // and rg; `-q` with a match still exits 0.
    let code = search_exit_code(found_any.load(Ordering::Relaxed), quiet, had_io_error);
    if quiet {
        let err_out = if is_rg { err_out } else { String::new() };
        return Ok((code, String::new(), err_out));
    }

    let mut collected = results.into_inner().map_err(|_| (2, "lock poisoned".to_string()))?;
    // Null-device operands are empty files: only GNU `grep -c` reports them (`NUL:0`).
    if !is_rg && count_only && !files_with_matches {
        for raw in &null_operands {
            collected.push((raw.clone(), format_count_line(raw, 0, show_prefix)));
        }
    }
    collected.sort_by(|a, b| a.0.cmp(&b.0));
    let total_len: usize = collected.iter().map(|(_, chunk)| chunk.len()).sum();
    let mut out = String::with_capacity(total_len);
    for (_, chunk) in collected {
        out.push_str(&chunk);
    }

    Ok((code, out, err_out))
}

#[cfg(all(test, windows))]
#[allow(clippy::too_many_arguments)]
pub(super) fn search_cached_tree(
    is_rg: bool,
    entries: &[CachedFileEntry],
    cwd: &Path,
    matcher: &grep_regex::RegexMatcher,
    types: &[String],
    globs: &[String],
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    show_prefix: bool,
    line_nums: bool,
    text_mode: bool,
    encoding_mode: EncodingMode,
    fallback_enc: Option<&'static encoding_rs::Encoding>,
    before_ctx: usize,
    after_ctx: usize,
    max_count: Option<u64>,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), (i32, String)> {
    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
        return Ok((124, String::new(), String::new()));
    }
    if entries.is_empty() {
        return Ok((1, String::new(), String::new()));
    }
    let ov = WorkspaceWalk::compile_overrides(cwd, globs).map_err(|e| (2, e))?;
    const STEAL_CHUNK: usize = 16;
    let _permit = WalkPermit::acquire();
    let workers = _permit.threads().min(entries.len()).max(1);
    let next_idx = AtomicUsize::new(0);
    let found_any = AtomicBool::new(false);
    let shard_results = Mutex::new(Vec::<(String, String)>::new());
    let explicit_grep_enc = match encoding_mode {
        EncodingMode::Explicit(enc) => to_grep_encoding(enc),
        EncodingMode::Auto | EncodingMode::None => None,
    };
    let bom_sniffing = encoding_mode.bom_sniffing();
    let errors = Mutex::new(Vec::<String>::new());

    std::thread::scope(|s| {
        for _ in 0..workers {
            let found_any_ref = &found_any;
            let shard_results_ref = &shard_results;
            let explicit_grep_enc_worker = explicit_grep_enc.clone();
            let errors = &errors;
            let ov_ref = ov.as_ref();
            let next_ref = &next_idx;
            s.spawn(move || {
                let mut local = Vec::new();
                let bin_det = if text_mode {
                    BinaryDetection::none()
                } else {
                    BinaryDetection::quit(b'\x00')
                };
                let mut searcher = build_searcher(
                    bin_det.clone(),
                    invert_match,
                    before_ctx,
                    after_ctx,
                    max_count,
                    explicit_grep_enc_worker,
                    bom_sniffing,
                );
                let mut fallback_searcher = if encoding_mode == EncodingMode::Auto {
                    fallback_enc.and_then(to_grep_encoding).map(|ge| {
                        build_searcher(
                            bin_det,
                            invert_match,
                            before_ctx,
                            after_ctx,
                            max_count,
                            Some(ge),
                            false,
                        )
                    })
                } else {
                    None
                };
                loop {
                    let start = next_ref.fetch_add(STEAL_CHUNK, Ordering::Relaxed);
                    if start >= entries.len() {
                        break;
                    }
                    let end = (start + STEAL_CHUNK).min(entries.len());
                    for e in &entries[start..end] {
                        if ctx.stats.abort_flag.load(Ordering::Relaxed)
                            || (quiet && found_any_ref.load(Ordering::Relaxed))
                        {
                            break;
                        }
                        if !e.is_file {
                            continue;
                        }
                        if ctx.root.is_some()
                            && e.is_symlink
                            && ctx
                                .resolve_path(cwd, &e.abs_path.to_string_lossy(), PathAccess::Read)
                                .is_err()
                        {
                            continue;
                        }
                        if !matches_types(&e.ext_lower, types) {
                            continue;
                        }
                        if let Some(ov_r) = ov_ref {
                            if !WorkspaceWalk::override_allows(ov_r, &e.abs_path, e.is_dir) {
                                continue;
                            }
                        }
                        let display = format_path_display(cwd, &e.abs_path);
                        match search_one_file(
                            &e.abs_path,
                            &display,
                            None,
                            false,
                            true,
                            matcher,
                            &mut searcher,
                            fallback_searcher.as_mut(),
                            invert_match,
                            only_matching,
                            quiet,
                            count_only,
                            files_with_matches,
                            show_prefix,
                            line_nums,
                            text_mode,
                            encoding_mode,
                            fallback_enc,
                            found_any_ref,
                            &ctx.stats.abort_flag,
                            !is_rg,
                        ) {
                            Ok(Some(chunk_out)) => local.push((display, chunk_out)),
                            Ok(None) => {}
                            Err(err) => {
                                if is_rg {
                                    if let Ok(mut errors) = errors.lock() {
                                        errors.push(format!("rg: {display}: {err}\n"));
                                    }
                                }
                            }
                        }
                    }
                    if ctx.stats.abort_flag.load(Ordering::Relaxed)
                        || (quiet && found_any_ref.load(Ordering::Relaxed))
                    {
                        break;
                    }
                }
                if !local.is_empty() {
                    if let Ok(mut g) = shard_results_ref.lock() {
                        g.extend(local);
                    }
                }
            });
        }
    });

    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
        return Ok((124, String::new(), String::new()));
    }
    let err_out = errors.into_inner().map_err(|_| (2, "lock poisoned".to_string()))?.concat();
    let code = search_exit_code(found_any.load(Ordering::Relaxed), quiet, !err_out.is_empty());
    if quiet {
        return Ok((code, String::new(), err_out));
    }
    let mut matched_pairs = shard_results.into_inner().unwrap_or_default();
    matched_pairs.sort_by(|a, b| a.0.cmp(&b.0));
    let total_len: usize = matched_pairs.iter().map(|(_, chunk)| chunk.len()).sum();
    let mut out = String::with_capacity(total_len);
    for (_, chunk) in matched_pairs {
        out.push_str(&chunk);
    }
    Ok((code, out, err_out))
}

#[allow(clippy::too_many_arguments)]
fn run_rg_counts(
    cwd: &Path,
    roots: &[PathBuf],
    patterns: &[String],
    matcher_patterns: &[String],
    fixed_strings: bool,
    case_mode: CaseMode,
    word_regexp: bool,
    hidden: bool,
    no_ignore: bool,
    text_mode: bool,
    encoding_mode: EncodingMode,
    fallback_enc: Option<&'static encoding_rs::Encoding>,
    no_messages: bool,
    max_depth: Option<usize>,
    globs: &[String],
    types: &[String],
    has_stdin: bool,
    stdin: Option<&mut ShellPipeReader>,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), (i32, String)> {
    let mut counts = vec![0usize; patterns.len()];
    let all_lower = !patterns.iter().any(|p| p.chars().any(|c| c.is_uppercase()));
    let all_has_upper = patterns.iter().all(|p| p.chars().any(|c| c.is_uppercase()));
    let ac_ci = match case_mode {
        CaseMode::Insensitive => Some(true),
        CaseMode::Smart => {
            if all_lower {
                Some(true)
            } else if all_has_upper {
                Some(false)
            } else {
                None
            }
        }
        CaseMode::Sensitive => Some(false),
    };
    let all_ascii = patterns.iter().all(|p| p.is_ascii());
    let use_ac =
        fixed_strings && !word_regexp && ac_ci.is_some() && (ac_ci == Some(false) || all_ascii);
    let ac = if use_ac {
        let ci = ac_ci.unwrap();
        Some(
            AhoCorasick::builder()
                .ascii_case_insensitive(ci)
                .build(patterns)
                .map_err(|e| (2, format!("rg: {e}")))?,
        )
    } else {
        None
    };
    let matchers: Vec<grep_regex::RegexMatcher> = if ac.is_none() {
        patterns
            .iter()
            .zip(matcher_patterns)
            .map(|(original, pattern)| {
                let mut b = RegexMatcherBuilder::new();
                b.fixed_strings(fixed_strings);
                case_mode.apply(&mut b);
                if word_regexp {
                    b.word(true);
                }
                b.build(pattern)
                    .map_err(|e| (2, format!("rg: invalid pattern '{original}': {e}")))
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        Vec::new()
    };

    let count_line = |raw_line: &[u8], acc: &mut [usize], seen: &mut [bool]| {
        let line = trim_crlf_bytes(raw_line);
        if let Some(ref automaton) = ac {
            seen.fill(false);
            for m in automaton.find_overlapping_iter(line) {
                let pid = m.pattern().as_usize();
                if !seen[pid] {
                    seen[pid] = true;
                    acc[pid] += 1;
                }
            }
        } else {
            for (idx, rm) in matchers.iter().enumerate() {
                if rm.is_match(line).unwrap_or(false) {
                    acc[idx] += 1;
                }
            }
        }
    };

    let mut err_out = String::new();
    if roots.is_empty() && has_stdin {
        if let Some(stdin) = stdin {
            let mut seen = vec![false; patterns.len()];
            for_each_decoded_line(
                PipeReaderAdapter(stdin.clone()),
                encoding_mode,
                fallback_enc,
                text_mode,
                |line| count_line(line, &mut counts, &mut seen),
            )
            .map_err(|e| (2, format!("rg: {e}")))?;
        }
    } else if !roots.is_empty() {
        let walk_cfg = WalkConfig {
            roots,
            cwd,
            standard_filters: true,
            hidden,
            no_ignore,
            max_depth,
            globs,
            types,
        };
        let ov_base = WorkspaceWalk::override_base(roots, cwd);
        let ov = WorkspaceWalk::compile_overrides(ov_base, globs).map_err(|e| (2, e))?;
        let total_acc = Mutex::new(vec![0usize; patterns.len()]);
        let read_errors = Mutex::new(Vec::<String>::new());
        let n_pats = patterns.len();

        struct CountsWorkerState {
            local: Vec<usize>,
            seen: Vec<bool>,
            local_errs: Vec<String>,
        }

        let visit_outcome = WorkspaceWalk::visit_entries_parallel(
            &walk_cfg,
            ctx,
            ov.as_ref(),
            true,
            true,
            true,
            || CountsWorkerState {
                local: vec![0usize; n_pats],
                seen: vec![false; n_pats],
                local_errs: Vec::new(),
            },
            |ws, entry, preloaded| {
                let bytes_res = if let Some(b) = preloaded {
                    Ok(SearchReadResult::Bytes(b))
                } else if entry.watched {
                    workspace_cache::global().read_or_probe_for_search(entry.abs_path, text_mode)
                } else {
                    Ok(SearchReadResult::StreamFromDisk)
                };
                let res = match bytes_res {
                    Ok(SearchReadResult::SkipBinary) => Ok(()),
                    Ok(SearchReadResult::Bytes(bytes)) => {
                        for_each_decoded_slice_line(
                            &bytes,
                            encoding_mode,
                            fallback_enc,
                            text_mode,
                            |line| count_line(line, &mut ws.local, &mut ws.seen),
                        );
                        Ok(())
                    }
                    Ok(SearchReadResult::StreamFromDisk) => File::open(entry.abs_path).and_then(|file| {
                        for_each_decoded_line(
                            file,
                            encoding_mode,
                            fallback_enc,
                            text_mode,
                            |line| count_line(line, &mut ws.local, &mut ws.seen),
                        )
                    }),
                    Err(err) => Err(err),
                };
                if let Err(err) = res {
                    ws.local_errs
                        .push(format!("rg: {}: {err}\n", entry.rel_path));
                }
            },
            |mut ws| {
                if let Ok(mut g) = total_acc.lock() {
                    for (dst, src) in g.iter_mut().zip(ws.local.iter()) {
                        *dst += *src;
                    }
                }
                if !ws.local_errs.is_empty() {
                    if let Ok(mut g) = read_errors.lock() {
                        g.append(&mut ws.local_errs);
                    }
                }
            },
        )
        .map_err(|e| (2, e))?;

        if visit_outcome.aborted || ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return Ok((124, String::new(), String::new()));
        }
        counts = total_acc.into_inner().unwrap_or(counts);
        let mut had_io_error = !visit_outcome.errors.is_empty();
        for e in visit_outcome.errors {
            if !no_messages {
                err_out.push_str(&format!("rg: {e}\n"));
            }
        }
        let errs = read_errors.into_inner().unwrap_or_default();
        if !errs.is_empty() {
            had_io_error = true;
            if !no_messages {
                for e in errs {
                    err_out.push_str(&e);
                }
            }
        }
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return Ok((124, String::new(), String::new()));
        }

        let mut out = String::new();
        let any = counts.iter().any(|&c| c > 0);
        for (pat, c) in patterns.iter().zip(counts.iter()) {
            out.push_str(&format!("{pat}\t{c}\n"));
        }
        return Ok((search_exit_code(any, false, had_io_error), out, err_out));
    }

    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
        return Ok((124, String::new(), String::new()));
    }

    let mut out = String::new();
    let any = counts.iter().any(|&c| c > 0);
    for (pat, c) in patterns.iter().zip(counts.iter()) {
        out.push_str(&format!("{pat}\t{c}\n"));
    }
    Ok((search_exit_code(any, false, !err_out.is_empty()), out, err_out))
}

#[allow(clippy::too_many_arguments)]
fn run_rg_files(
    roots: &[PathBuf],
    cwd: &Path,
    hidden: bool,
    no_ignore: bool,
    max_depth: Option<usize>,
    globs: &[String],
    types: &[String],
    ctx: &ExecCtx,
) -> Result<(i32, String, String), (i32, String)> {
    let walk_cfg = WalkConfig {
        roots,
        cwd,
        standard_filters: true,
        hidden,
        no_ignore,
        max_depth,
        globs,
        types,
    };
    let outcome = WorkspaceWalk::collect_files(&walk_cfg, ctx, true, true).map_err(|e| (2, e))?;
    if outcome.aborted {
        return Ok((124, String::new(), String::new()));
    }
    let mut err_out = String::new();
    for e in outcome.errors {
        err_out.push_str(&format!("rg: {e}\n"));
    }
    let mut list: Vec<String> = outcome.files.into_iter().map(|f| f.rel_path).collect();
    list.sort();
    emit_skipped_hint(&ctx.stats, outcome.skipped_ignored, "--hidden --no-ignore");
    let code = search_exit_code(!list.is_empty(), false, !err_out.is_empty());
    let mut out = list.join("\n");
    if !out.is_empty() {
        out.push('\n');
    }
    Ok((code, out, err_out))
}

// ============================================================================
// Built-in: `fd` and `find`
// ============================================================================

pub(super) const FD_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("hidden", Some('H'), Some("hidden")),
    FlagSpec::flag("no_ignore", Some('I'), Some("no-ignore")),
    FlagSpec::flag("ignore_case", Some('i'), Some("ignore-case")),
    FlagSpec::flag("case_sensitive", Some('s'), Some("case-sensitive")),
    FlagSpec::flag("fixed_strings", Some('F'), Some("fixed-strings")),
    FlagSpec::flag("glob", Some('g'), Some("glob")),
    FlagSpec::flag("full_path", Some('p'), Some("full-path")),
    FlagSpec::flag("absolute_path", Some('a'), Some("absolute-path")),
    FlagSpec::flag("print0", Some('0'), Some("print0")),
    FlagSpec::opt_str("color", None, Some("color")),
    FlagSpec::str("extension", Some('e'), Some("extension")),
    FlagSpec::str("type", Some('t'), Some("type")),
    FlagSpec::usize_range("max_depth", Some('d'), Some("max-depth"), 0, usize::MAX),
    FlagSpec::usize_range("max_results", None, Some("max-results"), 1, usize::MAX),
    FlagSpec::flag("max_one", Some('1'), None),
    FlagSpec::str("exclude", Some('E'), Some("exclude")),
];

pub(super) struct FdCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for FdCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || match run_fd_sync(&args, &cwd, &ctx) {
                Ok((code, out)) => {
                    if !out.is_empty() {
                        let _ = stdout.write_all(out.as_bytes());
                    }
                    code
                }
                Err(e) => {
                    let _ = stderr.write_line(&format!("fd: {e}"));
                    if e.starts_with("[blocked by --root") { 1 } else { 2 }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(super) fn run_fd_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
) -> Result<(i32, String), String> {
    let parsed = PosixArgParser::parse("fd", FD_FLAGS, args, ParseOptions::default())
        .map_err(|e| e.strip_prefix("fd: ").unwrap_or(&e).to_string())?;

    let hidden = parsed.has("hidden");
    let no_ignore = parsed.has("no_ignore");
    let case_mode = match parsed.last_of(&["ignore_case", "case_sensitive"]) {
        Some("ignore_case") => CaseMode::Insensitive,
        Some("case_sensitive") => CaseMode::Sensitive,
        _ => CaseMode::Smart,
    };
    let fixed_strings = parsed.has("fixed_strings");
    let glob_mode = parsed.has("glob");
    let full_path = parsed.has("full_path");
    let absolute_path = parsed.has("absolute_path");
    let null_sep = parsed.has("print0");
    let max_depth = parsed.last_usize("max_depth");
    let max_results = match parsed.last_of(&["max_results", "max_one"]) {
        Some("max_results") => parsed.last_usize("max_results"),
        Some("max_one") => Some(1),
        _ => None,
    };
    let exts: Vec<String> = parsed
        .strs("extension")
        .into_iter()
        .map(|v| v.trim_start_matches('.').to_ascii_lowercase())
        .collect();
    let mut types = Vec::new();
    for v in parsed.strs("type") {
        let Some(c) = v.chars().next().filter(|c| matches!(c, 'f' | 'd' | 'l')) else {
            return Err(format!("invalid --type '{v}' (expected f, d, or l)"));
        };
        if v.len() > 1 {
            return Err(format!("invalid --type '{v}' (expected f, d, or l)"));
        }
        types.push(c);
    }
    let excludes: Vec<String> = parsed
        .strs("exclude")
        .into_iter()
        .map(|v| {
            let norm = v.replace('\\', "/");
            if norm.starts_with('!') {
                norm
            } else {
                format!("!{norm}")
            }
        })
        .collect();
    let positional = parsed.into_positionals();

    let (pattern_opt, roots): (Option<String>, Vec<PathBuf>) = if positional.is_empty() {
        (None, vec![ctx.resolve_path(cwd, ".", PathAccess::Read)?])
    } else {
        let mut iter = positional.into_iter();
        let pat = iter.next().unwrap();
        let rest: Vec<PathBuf> = iter
            .map(|p| ctx.resolve_path(cwd, &p, PathAccess::Read))
            .collect::<Result<Vec<_>, _>>()?;
        let lone_dir_root: Option<PathBuf> = if rest.is_empty() {
            match ctx.resolve_path(cwd, &pat, PathAccess::Read) {
                Ok(p) if p.is_dir() => Some(p),
                _ => None,
            }
        } else {
            None
        };
        if let Some(dir_root) = lone_dir_root {
            (None, vec![dir_root])
        } else if rest.is_empty() {
            (Some(pat), vec![ctx.resolve_path(cwd, ".", PathAccess::Read)?])
        } else {
            (Some(pat), rest)
        }
    };
    let roots: Vec<PathBuf> = roots
        .into_iter()
        .map(|p| if p.is_dir() { canonicalize_clean(&p).unwrap_or(p) } else { p })
        .collect();

    let glob_ov = if glob_mode {
        if let Some(p) = &pattern_opt {
            let mut ob = OverrideBuilder::new("");
            ob.add(&p.replace('\\', "/"))
                .map_err(|e| format!("invalid glob '{p}': {e}"))?;
            Some(ob.build().map_err(|e| format!("invalid glob '{p}': {e}"))?)
        } else {
            None
        }
    } else {
        None
    };

    let regex_matcher = if !glob_mode {
        if let Some(p) = &pattern_opt {
            let mut b = RegexMatcherBuilder::new();
            b.fixed_strings(fixed_strings);
            case_mode.apply(&mut b);
            Some(b.build(p).map_err(|e| format!("invalid pattern '{p}': {e}"))?)
        } else {
            None
        }
    } else {
        None
    };

    let walk_cfg = WalkConfig {
        roots: &roots,
        cwd,
        standard_filters: true,
        hidden,
        no_ignore,
        max_depth,
        globs: &excludes,
        types: &[],
    };
    let ov_base = WorkspaceWalk::override_base(&roots, cwd);
    let ov = WorkspaceWalk::compile_overrides(ov_base, &excludes)?;
    // Filter inside the visit closure so rejected entries never allocate an
    // owned `WalkedFile`; only matches are pushed.
    let matched: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let outcome = WorkspaceWalk::visit_entries_parallel(
        &walk_cfg,
        ctx,
        ov.as_ref(),
        false,
        false,
        false,
        Vec::<String>::new,
        |local, entry, _bytes| {
            if !types.is_empty() {
                let matches_t = types.iter().any(|t| match t {
                    'f' => entry.is_file,
                    'd' => entry.is_dir,
                    'l' => entry.is_symlink,
                    _ => false,
                });
                if !matches_t {
                    return;
                }
            }
            if !exts.is_empty() && (!entry.is_file || !exts.iter().any(|e| e == entry.ext_lower)) {
                return;
            }
            let rel: &str = entry.rel_path.as_ref();
            let fname_or_rel = if entry.file_name.is_empty() { rel } else { entry.file_name };
            let target_str = if full_path { rel } else { fname_or_rel };
            if let Some(ref gp) = glob_ov {
                if !gp.matched(target_str, false).is_whitelist() {
                    return;
                }
            }
            if let Some(ref rm) = regex_matcher {
                if !matches!(rm.is_match(target_str.as_bytes()), Ok(true)) {
                    return;
                }
            }
            local.push(if absolute_path {
                entry.abs_path.to_string_lossy().replace('\\', "/")
            } else {
                rel.to_string()
            });
        },
        |mut local| {
            if !local.is_empty() {
                if let Ok(mut g) = matched.lock() {
                    g.append(&mut local);
                }
            }
        },
    )?;
    if outcome.aborted {
        return Ok((124, String::new()));
    }
    let mut list = matched.into_inner().unwrap_or_default();

    emit_skipped_hint(&ctx.stats, outcome.skipped_ignored, "-HI");
    // Sort before truncating so `--max-results N` / `-1` stay deterministic
    // regardless of parallel walk order.
    list.sort();
    if let Some(limit) = max_results {
        list.truncate(limit);
    }
    let mut out = if null_sep {
        list.join("\0")
    } else {
        list.join("\n")
    };
    if !out.is_empty() {
        out.push(if null_sep { '\0' } else { '\n' });
    }
    Ok((0, out))
}

pub(super) struct FindCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for FindCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env = context.state.env_vars().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                match run_find_sync(&args, &cwd, &env, &ctx) {
                    Ok((code, out, err)) => {
                        if !out.is_empty() {
                            let _ = stdout.write_all(out.as_bytes());
                        }
                        if !err.is_empty() {
                            let _ = stderr.write_all(err.as_bytes());
                        }
                        code
                    }
                    Err(e) => {
                        let _ = stderr.write_line(&format!("find: {e}"));
                        if e.starts_with("[blocked by --root") { 1 } else { 2 }
                    }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

/// Pre-scans `find` arguments for unsupported predicates so external fallback can run
/// before the built-in walks the filesystem.
pub(super) fn check_find_unsupported_expr(args: &[String]) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a.starts_with('-') || a == "!" {
            break;
        }
        i += 1;
    }
    while i < args.len() {
        match args[i].as_str() {
            "!" | "-not" | "-print" | "-a" | "-and" => i += 1,
            "-maxdepth" | "-mindepth" | "-type" | "-name" | "-iname" | "-path" => {
                i += 2;
            }
            "-exec" => {
                i += 1;
                while i < args.len() && args[i] != ";" && args[i] != "+" {
                    i += 1;
                }
                i += 1;
            }
            other => return Some(format!("find: unsupported flag/expression '{other}'")),
        }
    }
    None
}

pub(super) fn run_find_sync(
    args: &[String],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), String> {
    let stats = &ctx.stats;
    let mut roots = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a.starts_with('-') || a == "!" {
            break;
        }
        roots.push(ctx.resolve_path(cwd, a, PathAccess::Read)?);
        i += 1;
    }
    if roots.is_empty() {
        roots.push(ctx.resolve_path(cwd, ".", PathAccess::Read)?);
    }
    let roots: Vec<PathBuf> = roots
        .into_iter()
        .map(|p| if p.is_dir() { canonicalize_clean(&p).unwrap_or(p) } else { p })
        .collect();

    let mut max_depth: Option<usize> = None;
    let mut min_depth: usize = 0;
    let mut type_filter: Option<(bool, char)> = None;
    let mut name_filters: Vec<(bool, bool, glob::Pattern)> = Vec::new();
    let mut path_filters: Vec<(bool, glob::Pattern)> = Vec::new();
    let mut exec_cmd: Option<(String, Vec<String>, bool)> = None;

    let mut next_negated = false;
    while i < args.len() {
        let a = &args[i];
        match a.as_str() {
            "!" | "-not" => {
                next_negated = !next_negated;
                i += 1;
            }
            "-maxdepth" => {
                i += 1;
                let v = args.get(i).ok_or("-maxdepth requires a value")?;
                max_depth = Some(v.parse().map_err(|_| format!("invalid -maxdepth '{v}'"))?);
                next_negated = false;
                i += 1;
            }
            "-mindepth" => {
                i += 1;
                let v = args.get(i).ok_or("-mindepth requires a value")?;
                min_depth = v.parse().map_err(|_| format!("invalid -mindepth '{v}'"))?;
                next_negated = false;
                i += 1;
            }
            "-type" => {
                i += 1;
                let v = args.get(i).ok_or("-type requires a value")?;
                let c = v.chars().next().ok_or("empty -type")?;
                type_filter = Some((next_negated, c));
                next_negated = false;
                i += 1;
            }
            "-name" => {
                i += 1;
                let v = args.get(i).ok_or("-name requires a pattern")?;
                let pat =
                    glob::Pattern::new(v).map_err(|e| format!("invalid -name '{v}': {e}"))?;
                name_filters.push((next_negated, false, pat));
                next_negated = false;
                i += 1;
            }
            "-iname" => {
                i += 1;
                let v = args.get(i).ok_or("-iname requires a pattern")?;
                let pat = glob::Pattern::new(&v.to_ascii_lowercase())
                    .map_err(|e| format!("invalid -iname '{v}': {e}"))?;
                name_filters.push((next_negated, true, pat));
                next_negated = false;
                i += 1;
            }
            "-path" => {
                i += 1;
                let v = args.get(i).ok_or("-path requires a pattern")?;
                let pat =
                    glob::Pattern::new(v).map_err(|e| format!("invalid -path '{v}': {e}"))?;
                path_filters.push((next_negated, pat));
                next_negated = false;
                i += 1;
            }
            "-exec" => {
                i += 1;
                let mut cmd_parts = Vec::new();
                let mut batch_plus = false;
                while i < args.len() {
                    if args[i] == ";" {
                        break;
                    }
                    if args[i] == "+" {
                        batch_plus = true;
                        break;
                    }
                    cmd_parts.push(args[i].clone());
                    i += 1;
                }
                if i >= args.len() {
                    return Err("-exec missing ';' or '+' terminator".to_string());
                }
                if cmd_parts.is_empty() {
                    return Err("-exec missing command".to_string());
                }
                let prog = cmd_parts.remove(0);
                exec_cmd = Some((prog, cmd_parts, batch_plus));
                next_negated = false;
                i += 1;
            }
            "-print" | "-a" | "-and" => {
                next_negated = false;
                i += 1;
            }
            other => return Err(format!("unsupported expression '{other}'")),
        }
    }

    let permit = WalkPermit::acquire();
    let wb = build_walk(&roots, false, true, true, max_depth, false, permit.threads());

    let out_paths = Arc::new(Mutex::new(Vec::<String>::new()));
    let type_filter = Arc::new(type_filter);
    let name_filters = Arc::new(name_filters);
    let path_filters = Arc::new(path_filters);
    let cwd_owned = cwd.to_path_buf();
    let single_root_prefix = if roots.len() == 1 {
        Some(Arc::new((
            roots[0].clone(),
            DisplayPrefix::resolve(&cwd_owned, &roots[0]),
        )))
    } else {
        None
    };

    struct FlushFind {
        local: Vec<String>,
        shared: Arc<Mutex<Vec<String>>>,
    }
    impl Drop for FlushFind {
        fn drop(&mut self) {
            if !self.local.is_empty() {
                if let Ok(mut g) = self.shared.lock() {
                    g.append(&mut self.local);
                }
            }
        }
    }

    wb.build_parallel().run(|| {
        let out_paths = out_paths.clone();
        let type_filter = type_filter.clone();
        let name_filters = name_filters.clone();
        let path_filters = path_filters.clone();
        let cwd_owned = cwd_owned.clone();
        let single_root_prefix = single_root_prefix.clone();
        let ctx_worker = ctx.clone();
        let mut flush = FlushFind {
            local: Vec::new(),
            shared: out_paths,
        };

        Box::new(move |entry| {
            if ctx_worker.stats.abort_flag.load(Ordering::Relaxed) {
                return WalkState::Quit;
            }
            let e = match entry {
                Ok(e) => e,
                Err(_) => return WalkState::Continue,
            };
            if e.depth() < min_depth {
                return WalkState::Continue;
            }
            if ctx_worker.root.is_some()
                && e.path_is_symlink()
                && ctx_worker
                    .resolve_path(&cwd_owned, &e.path().to_string_lossy(), PathAccess::Read)
                    .is_err()
            {
                return WalkState::Continue;
            }
            let path = e.path();
            let ft = e.file_type();

            if let Some((neg, tc)) = *type_filter {
                let m = match tc {
                    'f' => ft.map(|f| f.is_file()).unwrap_or(false),
                    'd' => ft.map(|f| f.is_dir()).unwrap_or(false),
                    'l' => ft.map(|f| f.is_symlink()).unwrap_or(false),
                    _ => false,
                };
                if m == neg {
                    return WalkState::Continue;
                }
            }

            let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let file_name_lower = file_name.to_ascii_lowercase();
            for (neg, ci, pat) in name_filters.iter() {
                let m = if *ci {
                    pat.matches(&file_name_lower)
                } else {
                    pat.matches(file_name)
                };
                if m == *neg {
                    return WalkState::Continue;
                }
            }

            let rel = if let Some(ref sr) = single_root_prefix {
                sr.1.format_walk_entry(&sr.0, path, None).into_owned()
            } else {
                format_path_display(&cwd_owned, path)
            };
            for (neg, pat) in path_filters.iter() {
                if pat.matches(&rel) == *neg {
                    return WalkState::Continue;
                }
            }

            flush.local.push(rel);
            WalkState::Continue
        })
    });

    if stats.abort_flag.load(Ordering::Relaxed) {
        return Ok((124, String::new(), String::new()));
    }
    let mut list = out_paths.lock().map_err(|_| "lock poisoned".to_string())?;
    list.sort();

    if let Some((prog, tpl, batch_plus)) = exec_cmd {
        if list.is_empty() {
            return Ok((0, String::new(), String::new()));
        }
        let mut overall_code = 0;
        let mut all_out = String::new();
        let mut all_err = String::new();
        if batch_plus {
            const FIND_BATCH_CMD_BUDGET: usize = 16_384;
            let tpl_fixed_bytes: usize = tpl
                .iter()
                .filter(|t| t.as_str() != "{}")
                .map(|t| t.len() + 3)
                .sum::<usize>()
                + prog.len()
                + 16;
            let has_placeholder = tpl.iter().any(|t| t == "{}");
            let mut offset = 0usize;
            while offset < list.len() {
                if stats.abort_flag.load(Ordering::Relaxed) {
                    return Ok((124, all_out, all_err));
                }
                let mut used_bytes = tpl_fixed_bytes;
                let mut end = offset;
                while end < list.len() {
                    let arg_cost = list[end].len() + 3;
                    if end > offset && used_bytes.saturating_add(arg_cost) > FIND_BATCH_CMD_BUDGET {
                        break;
                    }
                    used_bytes = used_bytes.saturating_add(arg_cost);
                    end += 1;
                }
                let chunk = &list[offset..end];
                offset = end;

                let mut full_args = Vec::with_capacity(tpl.len() + chunk.len());
                if has_placeholder {
                    for t in &tpl {
                        if t == "{}" {
                            full_args.extend(chunk.iter().cloned());
                        } else {
                            full_args.push(t.clone());
                        }
                    }
                } else {
                    full_args.extend(tpl.iter().cloned());
                    full_args.extend(chunk.iter().cloned());
                }
                let (code, o, e, used_ext) =
                    dispatch_subcommand(&prog, &full_args, cwd, env, ctx, None);
                if used_ext {
                    stats.used_external.store(true, Ordering::Relaxed);
                }
                if code != 0 {
                    overall_code = code;
                }
                all_out.push_str(&o);
                all_err.push_str(&e);
            }
        } else {
            for item in list.iter() {
                if stats.abort_flag.load(Ordering::Relaxed) {
                    return Ok((124, all_out, all_err));
                }
                let full_args: Vec<String> = tpl.iter().map(|t| t.replace("{}", item)).collect();
                let (code, o, e, used_ext) =
                    dispatch_subcommand(&prog, &full_args, cwd, env, ctx, None);
                if used_ext {
                    stats.used_external.store(true, Ordering::Relaxed);
                }
                if code != 0 {
                    overall_code = code;
                }
                all_out.push_str(&o);
                all_err.push_str(&e);
            }
        }
        return Ok((overall_code, all_out, all_err));
    }

    let mut out = list.join("\n");
    if !out.is_empty() {
        out.push('\n');
    }
    Ok((0, out, String::new()))
}

// Keep unused-import lints quiet on platforms/configs where NoError isn't directly named
const _: Option<NoError> = None;

#[cfg(test)]
mod tests {
    use super::basic_regex_to_rust;
    use crate::shell::run_command;

    fn temp_dir(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("fastsh_search_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn bre_translation_swaps_escaped_and_bare_operators() {
        let cases = [
            (r"test(\|foo", r"test\(|foo"),
            (r"foo\|bar", "foo|bar"),
            (r"a\{1,3\}", "a{1,3}"),
            (r"^\(ab\|cd\)\+$", "^(ab|cd)+$"),
            (r"^ab\{2\}c\?d$", "^ab{2}c?d$"),
            ("^(a|+){}?$", r"^\(a\|\+\)\{\}\?$"),
            // A literal `[` inside a bracket does not nest: the trailing `(` stays literal.
            ("[a[b](", r"[a\[b]\("),
            ("^[[:alpha:]+|]($", r"^[[:alpha:]+|]\($"),
            ("[[=e=][.-.]](", r"[[=e=][.-.]]\("),
            ("^[]][^]]($", r"^[]][^]]\($"),
            (r"^a\\($", r"^a\\\($"),
            (r"^\p{Greek}($", r"^\p{Greek}\($"),
            ("*star", r"\*star"),
            ("^*star", r"^\*star"),
            (r"\(*x\)", r"(\*x)"),
            ("a*b", "a*b"),
            (r"\.\*", r"\.\*"),
            ("plain", "plain"),
        ];
        for (bre, ere) in cases {
            assert_eq!(basic_regex_to_rust(bre), ere, "BRE {bre:?}");
        }
    }

    #[tokio::test]
    async fn grep_uses_basic_regex_operators_by_default() {
        for (command, expected) in [
            (r#"echo "test(1)" | grep "^test(\|^foo""#, "test(1)"),
            (r"echo bar | grep 'foo\|bar'", "bar"),
            (r"echo xaaay | grep 'xa\{1,3\}y'", "xaaay"),
            (r"echo 'xb(' | grep 'x[a[b]('", "xb("),
            (r"echo cdcd | grep -e '^foo$' -e '^\(ab\|cd\)\+$'", "cdcd"),
            (r"echo '(a|+){}?' | grep '^(a|+){}?$'", "(a|+){}?"),
            (r"echo '+(' | grep '^[[:alpha:]+|]($'", "+("),
            (r"echo 'test(1)' | grep --counts -e '^test('", "^test(\t1"),
        ] {
            let result = run_command(command, None, None).await.unwrap();
            assert_eq!(result.exit_code, 0, "{command}: {}", result.stderr);
            assert_eq!(result.stdout.trim_end(), expected, "{command}");
        }
        // In BRE a bare `|` is literal, so plain `foo|bar` does not alternate.
        let r = run_command(r"echo bar | grep 'foo|bar'", None, None).await.unwrap();
        assert_eq!(r.exit_code, 1, "{}", r.stdout);
    }

    #[tokio::test]
    async fn grep_extended_fixed_and_rg_patterns_keep_their_syntax() {
        for (command, expected) in [
            (r"echo cdcd | grep -E '^(ab|cd)+$'", "cdcd"),
            (r"echo bar | grep -E 'foo|bar'", "bar"),
            (r"echo '^a+b$' | grep -F '^a+b$'", "^a+b$"),
            (r"echo 'a\|b' | grep -F 'a\|b'", r"a\|b"),
            (r"echo cdcd | rg '^(ab|cd)+$'", "cdcd"),
            (r"echo bar | rg 'foo|bar'", "bar"),
        ] {
            let result = run_command(command, None, None).await.unwrap();
            assert_eq!(result.exit_code, 0, "{command}: {}", result.stderr);
            assert_eq!(result.stdout.trim_end(), expected, "{command}");
        }
    }

    #[tokio::test]
    async fn grep_count_reports_zero_match_files_but_rg_omits_them() {
        let dir = temp_dir("count_zero");
        std::fs::write(dir.join("a.txt"), "hit\nmiss\nhit\n").unwrap();
        std::fs::write(dir.join("b.txt"), "nothing\n").unwrap();
        let cwd = dir.to_string_lossy().into_owned();

        let r = run_command("grep -c hit a.txt b.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert!(r.stdout.contains("a.txt:2"), "{}", r.stdout);
        assert!(r.stdout.contains("b.txt:0"), "{}", r.stdout);

        let r_single = run_command("grep -c hit b.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(r_single.exit_code, 1, "{}", r_single.stderr);
        assert_eq!(r_single.stdout, "0\n");

        let r_rg = run_command("rg -c hit a.txt b.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(r_rg.exit_code, 0, "{}", r_rg.stderr);
        assert!(r_rg.stdout.contains("a.txt:2"), "{}", r_rg.stdout);
        assert!(!r_rg.stdout.contains("b.txt"), "{}", r_rg.stdout);

        let r_l = run_command("grep -lc hit a.txt b.txt", Some(&cwd), None).await.unwrap();
        assert!(!r_l.stdout.contains("b.txt"), "-l wins over -c: {}", r_l.stdout);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(windows)]
    #[tokio::test]
    async fn grep_and_rg_treat_dev_null_as_empty_file() {
        let dir = temp_dir("dev_null");
        std::fs::write(dir.join("f.txt"), "pat\n").unwrap();
        let cwd = dir.to_string_lossy().into_owned();

        let r = run_command("grep -c pat f.txt /dev/null", Some(&cwd), None).await.unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert!(r.stderr.is_empty(), "{}", r.stderr);
        assert!(r.stdout.contains("f.txt:1"), "{}", r.stdout);
        assert!(
            r.stdout.contains("/dev/null:0") || r.stdout.contains("NUL:0"),
            "{}",
            r.stdout
        );

        let r_prefix = run_command("grep pat f.txt NUL", Some(&cwd), None).await.unwrap();
        assert_eq!(r_prefix.exit_code, 0, "{}", r_prefix.stderr);
        assert!(r_prefix.stdout.contains("f.txt:pat"), "{}", r_prefix.stdout);

        for cmd in ["grep pat /dev/null", "rg pat /dev/null", "grep -r pat NUL", "rg -c pat NUL"] {
            let r = run_command(cmd, Some(&cwd), None).await.unwrap();
            assert_eq!(r.exit_code, 1, "{cmd}: {}", r.stderr);
            assert!(r.stderr.is_empty(), "{cmd}: {}", r.stderr);
            assert!(r.stdout.is_empty(), "{cmd}: {}", r.stdout);
        }
        let r_c = run_command("grep -c pat /dev/null", Some(&cwd), None).await.unwrap();
        assert_eq!(r_c.exit_code, 1);
        assert_eq!(r_c.stdout, "0\n");

        let r_root = crate::shell::run_command_with_root("grep pat f.txt /dev/null", Some(&cwd), None, Some(&dir))
            .await
            .unwrap();
        assert_eq!(r_root.exit_code, 0, "{}", r_root.stderr);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn grep_missing_file_exits_2_like_rg() {
        let dir = temp_dir("missing");
        std::fs::write(dir.join("f.txt"), "pat\n").unwrap();
        let cwd = dir.to_string_lossy().into_owned();
        for cmd in ["grep pat missing.txt", "rg pat missing.txt", "grep pat f.txt missing.txt"] {
            let r = run_command(cmd, Some(&cwd), None).await.unwrap();
            assert_eq!(r.exit_code, 2, "{cmd}: out={} err={}", r.stdout, r.stderr);
            assert!(r.stderr.contains("missing.txt"), "{cmd}: {}", r.stderr);
        }
        let r_q = run_command("grep -q pat f.txt missing.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(r_q.exit_code, 0, "-q with a match still succeeds: {}", r_q.stderr);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn fd_max_results_and_filters_survive_in_visit_filtering() {
        let dir = temp_dir("fd_filter");
        for name in ["b.rs", "a.rs", "c.txt"] {
            std::fs::write(dir.join(name), "x").unwrap();
        }
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(dir.join("sub").join("d.rs"), "x").unwrap();
        let cwd = dir.to_string_lossy().into_owned();

        let r = run_command("fd -e rs", Some(&cwd), None).await.unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        let lines: Vec<&str> = r.stdout.lines().collect();
        assert_eq!(lines, vec!["a.rs", "b.rs", "sub/d.rs"], "{}", r.stdout);

        let r_max = run_command("fd -e rs --max-results 2", Some(&cwd), None).await.unwrap();
        assert_eq!(r_max.stdout.lines().collect::<Vec<_>>(), vec!["a.rs", "b.rs"]);
        let r_one = run_command("fd -1 -e rs", Some(&cwd), None).await.unwrap();
        assert_eq!(r_one.stdout, "a.rs\n");

        let r_dir = run_command("fd -t d", Some(&cwd), None).await.unwrap();
        assert_eq!(r_dir.stdout.trim(), "sub", "{}", r_dir.stdout);
        let r_pat = run_command("fd '^c'", Some(&cwd), None).await.unwrap();
        assert_eq!(r_pat.stdout.trim(), "c.txt", "{}", r_pat.stdout);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
