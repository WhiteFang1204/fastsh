use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

use deno_task_shell::{
    ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader, ShellPipeWriter,
};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use grep_matcher::{Captures, Matcher};
use grep_regex::RegexMatcherBuilder;

use crate::args::{FlagSpec, ParseOptions, PosixArgParser};
use crate::atomic_fs::write_atomic_safe;
use crate::diff::{self, DiffOp};
use crate::workspace_cache;

use super::fence::{
    canonicalize_clean, check_path_within_root_access, is_null_device, paths_equal_ci,
    raw_implies_dir_target, validate_safe_write_path_components, ExecCtx, PathAccess,
};
use super::fs_ops::{arg_strings, cmp_ascii_ci, read_text_inputs};

// ============================================================================
// Built-in: `sort`
// ============================================================================

pub(super) const SORT_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("reverse", Some('r'), Some("reverse")),
    FlagSpec::flag("numeric", Some('n'), Some("numeric-sort")),
    FlagSpec::flag("human", Some('h'), Some("human-numeric-sort")),
    FlagSpec::flag("unique", Some('u'), Some("unique")),
    FlagSpec::flag("ignore_case", Some('f'), Some("ignore-case")),
    FlagSpec::flag("ignore_blanks", Some('b'), Some("ignore-leading-blanks")),
    FlagSpec::str("key", Some('k'), Some("key")),
    FlagSpec::str("field_sep", Some('t'), Some("field-separator")),
];

pub(super) struct SortCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for SortCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_sort_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn leading_numeric_prefix(s: &str) -> f64 {
    let trimmed = s.trim_start();
    let mut end = 0;
    let mut seen_digit = false;
    let mut seen_dot = false;
    for (idx, ch) in trimmed.char_indices() {
        if idx == 0 && (ch == '-' || ch == '+') {
            end = idx + ch.len_utf8();
        } else if ch.is_ascii_digit() {
            seen_digit = true;
            end = idx + 1;
        } else if ch == '.' && !seen_dot {
            seen_dot = true;
            end = idx + 1;
        } else {
            break;
        }
    }
    if !seen_digit {
        return 0.0;
    }
    trimmed[..end].parse::<f64>().unwrap_or(0.0)
}

fn parse_human_sort_num(s: &str) -> f64 {
    let trimmed = s.trim_start();
    let mut end = 0;
    for (idx, ch) in trimmed.char_indices() {
        if (idx == 0 && (ch == '-' || ch == '+')) || ch.is_ascii_digit() || ch == '.' {
            end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    if end == 0 {
        return 0.0;
    }
    let base = trimmed[..end].parse::<f64>().unwrap_or(0.0);
    let mul = match trimmed[end..].chars().next().map(|c| c.to_ascii_uppercase()) {
        Some('K') => 1024.0,
        Some('M') => 1024.0 * 1024.0,
        Some('G') => 1024.0 * 1024.0 * 1024.0,
        Some('T') => 1024.0 * 1024.0 * 1024.0 * 1024.0,
        _ => 1.0,
    };
    base * mul
}

#[derive(Clone, Copy)]
struct SortKeySpec {
    start_col: Option<usize>,
    start_char: Option<usize>,
    end_col: Option<usize>,
    end_char: Option<usize>,
    numeric: bool,
    reverse: bool,
    human: bool,
    ignore_case: bool,
    ignore_blanks: bool,
}

#[derive(Clone, Copy)]
struct SortKeyVal {
    start: usize,
    end: usize,
    num: f64,
}

struct SortItem {
    line: String,
    keys: Vec<SortKeyVal>,
}

fn find_field_bounds(line: &str, field_sep: Option<char>, target_1based: usize) -> Option<(usize, usize)> {
    if target_1based == 0 {
        return None;
    }
    if let Some(sep) = field_sep {
        let mut idx = 1usize;
        let mut start = 0usize;
        for (byte_idx, ch) in line.char_indices() {
            if ch == sep {
                if idx == target_1based {
                    return Some((start, byte_idx));
                }
                idx += 1;
                start = byte_idx + ch.len_utf8();
            }
        }
        if idx == target_1based {
            Some((start, line.len()))
        } else {
            None
        }
    } else {
        let mut idx = 0usize;
        let mut in_word = false;
        let mut word_start = 0usize;
        for (byte_idx, ch) in line.char_indices() {
            if ch.is_whitespace() {
                if in_word {
                    if idx == target_1based {
                        return Some((word_start, byte_idx));
                    }
                    in_word = false;
                }
            } else if !in_word {
                in_word = true;
                idx += 1;
                word_start = byte_idx;
            }
        }
        if in_word && idx == target_1based {
            Some((word_start, line.len()))
        } else {
            None
        }
    }
}

fn sort_key_span(line: &str, spec: SortKeySpec, field_sep: Option<char>) -> (usize, usize) {
    let (mut start, mut end) = match spec.start_col {
        None => (0, line.len()),
        Some(sc) => {
            let Some((s0, _)) = find_field_bounds(line, field_sep, sc) else {
                return (0, 0);
            };
            let e0 = match spec.end_col {
                Some(ec) => {
                    if ec < sc {
                        return (0, 0);
                    }
                    match find_field_bounds(line, field_sep, ec) {
                        Some((_, e_end)) => e_end,
                        None => line.len(),
                    }
                }
                None => line.len(),
            };
            if s0 > e0 {
                return (0, 0);
            }
            (s0, e0)
        }
    };

    if spec.ignore_blanks && start < end {
        let trimmed = line[start..end].trim_start();
        start = end - trimmed.len();
    }
    if let Some(c_off) = spec.start_char {
        let skip = c_off.saturating_sub(1);
        if let Some((rel, _)) = line[start..end].char_indices().nth(skip) {
            start += rel;
        } else {
            return (0, 0);
        }
    }
    if let (Some(ec), Some(e_char)) = (spec.end_col, spec.end_char) {
        if e_char > 0 {
            if let Some((es, ee)) = find_field_bounds(line, field_sep, ec) {
                let mut field_slice_start = es;
                if spec.ignore_blanks && field_slice_start < ee {
                    let trimmed = line[field_slice_start..ee].trim_start();
                    field_slice_start = ee - trimmed.len();
                }
                let cut = line[field_slice_start..ee]
                    .char_indices()
                    .nth(e_char)
                    .map(|(rel, _)| field_slice_start + rel)
                    .unwrap_or(ee);
                end = end.min(cut);
            }
        }
    }
    if start > end {
        (0, 0)
    } else {
        (start, end)
    }
}

fn parse_key_endpoint<'a>(part: &'a str, full_spec: &str) -> Result<(usize, Option<usize>, &'a str), String> {
    let digits_end = part
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(part.len());
    let col = part[..digits_end]
        .parse::<usize>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("sort: invalid key specification '{full_spec}'"))?;
    let mut rem = &part[digits_end..];
    let char_pos = if let Some(after_dot) = rem.strip_prefix('.') {
        let c_end = after_dot
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(after_dot.len());
        if c_end == 0 {
            return Err(format!("sort: invalid key specification '{full_spec}'"));
        }
        let cp = after_dot[..c_end]
            .parse::<usize>()
            .map_err(|_| format!("sort: invalid key specification '{full_spec}'"))?;
        rem = &after_dot[c_end..];
        Some(cp)
    } else {
        None
    };
    Ok((col, char_pos, rem))
}

fn parse_sort_key_spec(spec: &str, globals: SortKeySpec) -> Result<SortKeySpec, String> {
    let mut parts = spec.split(',');
    let start_str = parts.next().unwrap_or("");
    let end_str = parts.next();
    if parts.next().is_some() {
        return Err(format!("sort: invalid key specification '{spec}'"));
    }

    let (start_col, start_char, start_mods) = parse_key_endpoint(start_str, spec)?;
    let (end_col, end_char, end_mods) = if let Some(es) = end_str {
        let (ec, echar, em) = parse_key_endpoint(es, spec)?;
        (Some(ec), echar, em)
    } else {
        (None, None, "")
    };

    let mut numeric = false;
    let mut reverse = false;
    let mut human = false;
    let mut ignore_case = false;
    let mut ignore_blanks = false;
    let mut any_mod = false;

    for ch in start_mods.chars().chain(end_mods.chars()) {
        match ch {
            'n' => {
                numeric = true;
                any_mod = true;
            }
            'r' => {
                reverse = true;
                any_mod = true;
            }
            'h' => {
                human = true;
                any_mod = true;
            }
            'f' => {
                ignore_case = true;
                any_mod = true;
            }
            'b' => {
                ignore_blanks = true;
                any_mod = true;
            }
            other => {
                return Err(format!(
                    "sort: unsupported key modifier '-{other}' in '{spec}'"
                ));
            }
        }
    }

    if !any_mod {
        numeric = globals.numeric;
        reverse = globals.reverse;
        human = globals.human;
        ignore_case = globals.ignore_case;
        ignore_blanks = globals.ignore_blanks;
    }

    Ok(SortKeySpec {
        start_col: Some(start_col),
        start_char,
        end_col,
        end_char,
        numeric,
        reverse,
        human,
        ignore_case,
        ignore_blanks,
    })
}

fn compare_key_val(
    a_line: &str,
    b_line: &str,
    ka: SortKeyVal,
    kb: SortKeyVal,
    spec: SortKeySpec,
) -> std::cmp::Ordering {
    let sa = &a_line[ka.start..ka.end];
    let sb = &b_line[kb.start..kb.end];
    let ord = if spec.human || spec.numeric {
        ka.num.total_cmp(&kb.num)
    } else if spec.ignore_case {
        cmp_ascii_ci(sa, sb)
    } else {
        sa.cmp(sb)
    };
    if spec.reverse {
        ord.reverse()
    } else {
        ord
    }
}

pub(super) fn run_sort_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("sort", SORT_FLAGS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(msg) => {
            let _ = stderr.write_line(&msg);
            return 2;
        }
    };
    let global_spec = SortKeySpec {
        start_col: None,
        start_char: None,
        end_col: None,
        end_char: None,
        numeric: parsed.has("numeric"),
        reverse: parsed.has("reverse"),
        human: parsed.has("human"),
        ignore_case: parsed.has("ignore_case"),
        ignore_blanks: parsed.has("ignore_blanks"),
    };
    let unique = parsed.has("unique");
    let field_sep = parsed
        .last_str("field_sep")
        .and_then(|v| v.chars().next());

    let mut key_specs: Vec<SortKeySpec> = Vec::new();
    for k in parsed.strs("key") {
        match parse_sort_key_spec(k, global_spec) {
            Ok(spec) => key_specs.push(spec),
            Err(msg) => {
                let _ = stderr.write_line(&msg);
                return 2;
            }
        }
    }
    let has_explicit_keys = !key_specs.is_empty();
    if !has_explicit_keys {
        key_specs.push(global_spec);
    }

    let files = parsed.into_positionals();
    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "sort", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let mut items: Vec<SortItem> = lines
        .into_iter()
        .map(|line| {
            let keys = key_specs
                .iter()
                .map(|&spec| {
                    let (start, end) = sort_key_span(&line, spec, field_sep);
                    let key_slice = &line[start..end];
                    let num = if spec.human {
                        parse_human_sort_num(key_slice)
                    } else if spec.numeric {
                        leading_numeric_prefix(key_slice)
                    } else {
                        0.0
                    };
                    SortKeyVal { start, end, num }
                })
                .collect();
            SortItem { line, keys }
        })
        .collect();

    items.sort_by(|a, b| {
        for ((&spec, &ka), &kb) in key_specs.iter().zip(&a.keys).zip(&b.keys) {
            let ord = compare_key_val(&a.line, &b.line, ka, kb, spec);
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        let tie = if global_spec.ignore_case && !has_explicit_keys {
            cmp_ascii_ci(&a.line, &b.line)
        } else {
            a.line.cmp(&b.line)
        };
        if global_spec.reverse {
            tie.reverse()
        } else {
            tie
        }
    });

    if unique {
        items.dedup_by(|a, b| {
            key_specs
                .iter()
                .zip(&a.keys)
                .zip(&b.keys)
                .all(|((&spec, &ka), &kb)| {
                    if spec.human || spec.numeric {
                        ka.num == kb.num
                    } else if spec.ignore_case {
                        a.line[ka.start..ka.end].eq_ignore_ascii_case(&b.line[kb.start..kb.end])
                    } else {
                        a.line[ka.start..ka.end] == b.line[kb.start..kb.end]
                    }
                })
        });
    }

    if !items.is_empty() {
        let mut out = items
            .iter()
            .map(|item| item.line.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        out.push('\n');
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

// ============================================================================
// Built-in: `uniq`
// ============================================================================

pub(super) const UNIQ_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("count", Some('c'), Some("count")),
    FlagSpec::flag("repeated", Some('d'), Some("repeated")),
    FlagSpec::flag("unique", Some('u'), Some("unique")),
    FlagSpec::flag("ignore_case", Some('i'), Some("ignore-case")),
];

pub(super) struct UniqCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for UniqCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_uniq_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(super) fn run_uniq_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("uniq", UNIQ_FLAGS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(msg) => {
            let _ = stderr.write_line(&msg);
            return 2;
        }
    };
    let show_count = parsed.has("count");
    let only_dups = parsed.has("repeated");
    let only_unique = parsed.has("unique");
    let ignore_case = parsed.has("ignore_case");
    let files = parsed.into_positionals();
    if files.len() > 2 {
        let _ = stderr.write_line(&format!("uniq: extra operand '{}'", files[2]));
        return 2;
    }

    let input_files: Vec<String> = files.iter().take(1).cloned().collect();
    let output_file = files.get(1).filter(|s| s.as_str() != "-").cloned();
    let lines = match read_text_inputs(&input_files, cwd, ctx, &stdin, "uniq", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let mut groups: Vec<(String, usize)> = Vec::new();
    for line in lines {
        let same = groups.last().is_some_and(|(prev, _)| {
            if ignore_case {
                prev.eq_ignore_ascii_case(&line)
            } else {
                prev == &line
            }
        });
        if same {
            if let Some(last) = groups.last_mut() {
                last.1 += 1;
            }
        } else {
            groups.push((line, 1));
        }
    }

    let mut out = String::new();
    for (line, count) in groups {
        if only_dups && count < 2 {
            continue;
        }
        if only_unique && count > 1 {
            continue;
        }
        if show_count {
            out.push_str(&format!("{count:>7} {line}\n"));
        } else {
            out.push_str(&format!("{line}\n"));
        }
    }
    if let Some(out_raw) = output_file {
        if is_null_device(&out_raw) {
            return 0;
        }
        if raw_implies_dir_target(&out_raw) {
            let _ = stderr.write_line(&format!("uniq: {out_raw}: Is a directory"));
            return 2;
        }
        let resolved = match ctx.resolve_path(cwd, &out_raw, PathAccess::Write) {
            Ok(p) => p,
            Err(msg) => {
                let _ = stderr.write_line(&msg);
                return 1;
            }
        };
        if let Err(e) = validate_safe_write_path_components(&resolved, false) {
            let _ = stderr.write_line(&format!("uniq: {out_raw}: {e}"));
            return 2;
        }
        // #82: `uniq f f` rewrites its own input. `read_text_inputs` decoded it
        // (possibly lossily), so re-encode in the source encoding and refuse a
        // lossy round trip instead of silently writing U+FFFD over raw bytes.
        let in_place_src = input_files
            .first()
            .filter(|f| f.as_str() != "-" && !is_null_device(f))
            .and_then(|f| ctx.resolve_path(cwd, f, PathAccess::Read).ok())
            .filter(|src| uniq_same_file(src, &resolved));
        let encoded: std::borrow::Cow<'_, [u8]> = match in_place_src {
            Some(src) => {
                let raw_bytes = match std::fs::read(&src) {
                    Ok(b) => b,
                    Err(e) => {
                        let _ = stderr.write_line(&format!("uniq: {out_raw}: {e}"));
                        return 2;
                    }
                };
                let (decoded, src_enc) = crate::encoding::decode_bytes_smart_with_encoding(
                    &raw_bytes,
                    ctx.fallback_preference(),
                    true,
                );
                if let Err(msg) =
                    crate::encoding::verify_lossless_source_roundtrip(&raw_bytes, &decoded, src_enc)
                {
                    let _ = stderr.write_line(&format!("uniq: {out_raw}: {msg}"));
                    return 2;
                }
                let text = if decoded.text.contains("\r\n") {
                    out.replace('\n', "\r\n")
                } else {
                    out
                };
                match crate::encoding::encode_text_for_source(&text, src_enc) {
                    Ok(b) => std::borrow::Cow::Owned(b),
                    Err(msg) => {
                        let _ = stderr.write_line(&format!("uniq: {out_raw}: {msg}"));
                        return 2;
                    }
                }
            }
            None => std::borrow::Cow::Borrowed(out.as_bytes()),
        };
        if let Err(e) = write_atomic_safe(&resolved, &encoded, ctx.root.as_deref(), true) {
            let _ = stderr.write_line(&format!("uniq: {out_raw}: {e}"));
            return if e.kind() == std::io::ErrorKind::PermissionDenied { 1 } else { 2 };
        }
    } else if !out.is_empty() {
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

/// True when `a` and `b` name the same file (lexically, or after canonicalizing
/// existing paths, so `./f` / `F` / `sub/../f` all match).
fn uniq_same_file(a: &Path, b: &Path) -> bool {
    if paths_equal_ci(a, b) {
        return true;
    }
    match (canonicalize_clean(a), canonicalize_clean(b)) {
        (Ok(ca), Ok(cb)) => paths_equal_ci(&ca, &cb),
        _ => false,
    }
}

// ============================================================================
// Built-in: `sed` (line/range print, deletion, regex s/// substitution)
// ============================================================================

pub(super) const SED_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("quiet", Some('n'), Some("quiet")).with_aliases(&["silent"]),
    FlagSpec::flag("extended", Some('E'), Some("regexp-extended")),
    FlagSpec::flag("extended", Some('r'), None),
    FlagSpec::opt_str("in_place", Some('i'), Some("in-place")),
    FlagSpec::str("expression", Some('e'), Some("expression")),
];

pub(super) struct SedCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for SedCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_sed_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

#[derive(Clone)]
enum SedEndpoint {
    Line(usize),
    Last,
    Regex(grep_regex::RegexMatcher),
}

impl SedEndpoint {
    fn matches(&self, lnum: usize, total_lines: usize, line: &str) -> bool {
        match self {
            Self::Line(n) => lnum == *n,
            Self::Last => lnum == total_lines,
            Self::Regex(m) => m.is_match(line.as_bytes()).unwrap_or(false),
        }
    }

    fn matches_end(&self, lnum: usize, total_lines: usize, line: &str) -> bool {
        match self {
            Self::Line(n) => lnum >= *n,
            Self::Last => lnum == total_lines,
            Self::Regex(m) => m.is_match(line.as_bytes()).unwrap_or(false),
        }
    }
}

enum SedAddr {
    All,
    Single(SedEndpoint),
    LineRange(usize, Option<usize>),
    Span(SedEndpoint, SedEndpoint),
}

impl SedAddr {
    fn matches(&self, lnum: usize, total_lines: usize, line: &str, active: &mut bool) -> bool {
        match self {
            Self::All => true,
            Self::Single(ep) => ep.matches(lnum, total_lines, line),
            Self::LineRange(start, end) => lnum >= *start && end.map(|e| lnum <= e).unwrap_or(true),
            Self::Span(start_ep, end_ep) => {
                if !*active {
                    if start_ep.matches(lnum, total_lines, line) {
                        // POSIX: numeric end <= current line ends immediately; regex end starts checking on next line.
                        let end_now = matches!(end_ep, SedEndpoint::Line(n) if lnum >= *n)
                            || (matches!(end_ep, SedEndpoint::Last) && lnum == total_lines);
                        *active = !end_now;
                        true
                    } else {
                        false
                    }
                } else {
                    if end_ep.matches_end(lnum, total_lines, line) {
                        *active = false;
                    }
                    true
                }
            }
        }
    }
}

enum SedAction {
    Print,
    Delete,
    Quit,
    Sub {
        matcher: grep_regex::RegexMatcher,
        repl: String,
        global: bool,
        nth: Option<usize>,
        print_on_match: bool,
    },
}

struct SedRule {
    addr: SedAddr,
    action: SedAction,
}

/// Shared POSIX bracket-expression (`[...]`, `[]...]`, `[^]...]`, `[:...:]`, `[....]`, `[=..=]`)
/// state machine used by `sed` address/substitution scanners, BRE->ERE conversion, and `awk` regex
/// tokenization so delimiters like `/` inside `[...]` never terminate regex literals prematurely.
#[derive(Clone, Copy, Default)]
pub(crate) struct RegexClassState {
    in_class: bool,
    at_start: bool,
    after_caret: bool,
    posix_inner: Option<char>,
    posix_closing: bool,
}

impl RegexClassState {
    #[inline]
    pub(crate) fn in_class(&self) -> bool {
        self.in_class
    }

    pub(crate) fn step(&mut self, ch: char, next: Option<char>) {
        if !self.in_class {
            if ch == '[' {
                self.in_class = true;
                self.at_start = true;
                self.after_caret = false;
                self.posix_inner = None;
                self.posix_closing = false;
            }
            return;
        }
        if let Some(marker) = self.posix_inner {
            if self.posix_closing && ch == ']' {
                self.posix_inner = None;
                self.posix_closing = false;
            } else {
                self.posix_closing = ch == marker;
            }
            self.at_start = false;
            self.after_caret = false;
            return;
        }
        if self.at_start {
            if ch == '^' {
                self.at_start = false;
                self.after_caret = true;
                return;
            }
            self.at_start = false;
            if ch == ']' {
                return;
            }
            if ch == '[' && matches!(next, Some(':' | '.' | '=')) {
                self.posix_inner = next;
                self.posix_closing = false;
            }
            return;
        }
        if self.after_caret {
            self.after_caret = false;
            if ch == ']' {
                return;
            }
            if ch == '[' && matches!(next, Some(':' | '.' | '=')) {
                self.posix_inner = next;
                self.posix_closing = false;
            }
            return;
        }
        if ch == '[' && matches!(next, Some(':' | '.' | '=')) {
            self.posix_inner = next;
            self.posix_closing = false;
        } else if ch == ']' {
            self.in_class = false;
        }
    }
}

fn parse_sed_regex_addr<'a>(
    s: &'a str,
    extended: bool,
    last_regex: &mut Option<String>,
) -> Result<(grep_regex::RegexMatcher, &'a str), String> {
    let rest_after_slash = s
        .strip_prefix('/')
        .ok_or_else(|| "sed: expected '/' for regex address".to_string())?;
    let mut pat = String::new();
    let mut chars = rest_after_slash.char_indices().peekable();
    let mut end_idx = None;
    let mut class_state = RegexClassState::default();
    while let Some((idx, ch)) = chars.next() {
        if ch == '\\' {
            if let Some((_, next_ch)) = chars.next() {
                if next_ch != '/' || class_state.in_class() {
                    pat.push('\\');
                }
                pat.push(next_ch);
            }
        } else if ch == '/' && !class_state.in_class() {
            end_idx = Some(idx + 1);
            break;
        } else {
            let next_ch = chars.peek().map(|&(_, c)| c);
            class_state.step(ch, next_ch);
            pat.push(ch);
        }
    }
    let end = end_idx.ok_or("sed: unterminated regex address")?;
    let effective_pat = if pat.is_empty() {
        last_regex
            .clone()
            .ok_or_else(|| "sed: no previous regular expression".to_string())?
    } else {
        let ere = if extended {
            pat.clone()
        } else {
            bre_to_ere_parens(&pat)
        };
        *last_regex = Some(ere.clone());
        ere
    };
    let matcher = RegexMatcherBuilder::new()
        .build(&effective_pat)
        .map_err(|e| format!("sed: invalid address regex '{effective_pat}': {e}"))?;
    Ok((matcher, rest_after_slash[end..].trim_start()))
}

fn parse_sed_endpoint<'a>(
    s: &'a str,
    extended: bool,
    last_regex: &mut Option<String>,
) -> Result<Option<(SedEndpoint, &'a str)>, String> {
    let trimmed = s.trim_start();
    if trimmed.starts_with('/') {
        let (m, rest) = parse_sed_regex_addr(trimmed, extended, last_regex)?;
        return Ok(Some((SedEndpoint::Regex(m), rest)));
    }
    if let Some(rest) = trimmed.strip_prefix('$') {
        return Ok(Some((SedEndpoint::Last, rest.trim_start())));
    }
    let num_end = trimmed
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(trimmed.len());
    if num_end > 0 {
        let n: usize = trimmed[..num_end]
            .parse()
            .map_err(|_| "sed: invalid line number".to_string())?;
        return Ok(Some((SedEndpoint::Line(n), trimmed[num_end..].trim_start())));
    }
    Ok(None)
}

fn parse_sed_addr_prefix<'a>(
    s: &'a str,
    extended: bool,
    last_regex: &mut Option<String>,
) -> Result<(SedAddr, &'a str), String> {
    let trimmed = s.trim_start();
    if trimmed.is_empty() {
        return Err("empty sed command".to_string());
    }
    let Some((first_ep, rest)) = parse_sed_endpoint(trimmed, extended, last_regex)? else {
        return Ok((SedAddr::All, trimmed));
    };
    if let Some(after_comma) = rest.strip_prefix(',') {
        let Some((second_ep, rem)) = parse_sed_endpoint(after_comma, extended, last_regex)? else {
            return Err("sed: invalid range end".to_string());
        };
        let addr = match (first_ep, second_ep) {
            (SedEndpoint::Line(a), SedEndpoint::Line(b)) => SedAddr::LineRange(a, Some(b)),
            (SedEndpoint::Line(a), SedEndpoint::Last) => SedAddr::LineRange(a, None),
            (a, b) => SedAddr::Span(a, b),
        };
        return Ok((addr, rem));
    }
    Ok((SedAddr::Single(first_ep), rest))
}

fn parse_delimited_part(
    s: &str,
    delim: char,
    track_classes: bool,
) -> Result<(String, &str), String> {
    let mut out = String::new();
    let mut chars = s.char_indices().peekable();
    let mut class_state = RegexClassState::default();
    while let Some((idx, ch)) = chars.next() {
        if ch == '\\' {
            if let Some((_, next_ch)) = chars.next() {
                if next_ch == delim && !(track_classes && class_state.in_class()) {
                    out.push(delim);
                } else {
                    out.push('\\');
                    out.push(next_ch);
                }
            } else {
                out.push('\\');
            }
        } else if ch == delim && !(track_classes && class_state.in_class()) {
            return Ok((out, &s[idx + ch.len_utf8()..]));
        } else {
            if track_classes {
                let next_ch = chars.peek().map(|&(_, c)| c);
                class_state.step(ch, next_ch);
            }
            out.push(ch);
        }
    }
    Err(format!("sed: unterminated '{delim}' delimiter"))
}

fn bre_to_ere_parens(pat: &str) -> String {
    let mut out = String::with_capacity(pat.len());
    let mut chars = pat.chars().peekable();
    let mut class_state = RegexClassState::default();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some(esc @ ('(' | ')' | '{' | '}' | '+' | '?' | '|')) if !class_state.in_class() => {
                    out.push(esc)
                }
                Some(next) => {
                    out.push('\\');
                    out.push(next);
                }
                None => out.push('\\'),
            }
        } else if matches!(ch, '(' | ')' | '{' | '}' | '+' | '?' | '|') && !class_state.in_class() {
            out.push('\\');
            out.push(ch);
        } else {
            let next_ch = chars.peek().copied();
            class_state.step(ch, next_ch);
            out.push(ch);
        }
    }
    out
}

fn parse_sed_script(
    script: &str,
    extended: bool,
    last_regex: &mut Option<String>,
) -> Result<Vec<SedRule>, String> {
    let mut rules = Vec::new();
    let mut rem = script.trim();
    while !rem.is_empty() {
        rem = rem.trim_start_matches([';', ' ', '\t', '\r', '\n']);
        if rem.is_empty() {
            break;
        }
        let (addr, cmd_rest) = parse_sed_addr_prefix(rem, extended, last_regex)?;
        let Some(first) = cmd_rest.chars().next() else {
            return Err("sed: missing command after address".to_string());
        };
        match first {
            'p' => {
                rules.push(SedRule {
                    addr,
                    action: SedAction::Print,
                });
                rem = &cmd_rest[1..];
            }
            'd' => {
                rules.push(SedRule {
                    addr,
                    action: SedAction::Delete,
                });
                rem = &cmd_rest[1..];
            }
            'q' => {
                rules.push(SedRule {
                    addr,
                    action: SedAction::Quit,
                });
                rem = &cmd_rest[1..];
            }
            's' => {
                let after_s = &cmd_rest[1..];
                let delim = after_s
                    .chars()
                    .next()
                    .ok_or("sed: missing delimiter after 's'")?;
                let after_d1 = &after_s[delim.len_utf8()..];
                let (pat, after_pat) = parse_delimited_part(after_d1, delim, delim != '[')?;
                let (repl, after_repl) = parse_delimited_part(after_pat, delim, false)?;
                let flag_end = after_repl
                    .find(|c: char| !c.is_ascii_alphanumeric())
                    .unwrap_or(after_repl.len());
                let flags = &after_repl[..flag_end];
                let mut global = false;
                let mut case_insensitive = false;
                let mut print_on_match = false;
                let mut nth_digits = String::new();
                let mut digits_closed = false;
                for f in flags.chars() {
                    if f.is_ascii_digit() {
                        if digits_closed {
                            return Err(format!("sed: multiple occurrence counts in s-flags '{flags}'"));
                        }
                        nth_digits.push(f);
                    } else {
                        if !nth_digits.is_empty() {
                            digits_closed = true;
                        }
                        match f {
                            'g' => global = true,
                            'i' | 'I' => case_insensitive = true,
                            'p' => print_on_match = true,
                            other => return Err(format!("sed: unsupported s-flag '{other}'")),
                        }
                    }
                }
                let nth = if nth_digits.is_empty() {
                    None
                } else {
                    let n: usize = nth_digits
                        .parse()
                        .map_err(|_| format!("sed: invalid occurrence count '{nth_digits}'"))?;
                    if n == 0 {
                        return Err("sed: occurrence count must be >= 1".to_string());
                    }
                    Some(n)
                };
                let regex_pat = if pat.is_empty() {
                    last_regex
                        .clone()
                        .ok_or_else(|| "sed: no previous regular expression".to_string())?
                } else {
                    let ere = if extended {
                        pat.clone()
                    } else {
                        bre_to_ere_parens(&pat)
                    };
                    *last_regex = Some(ere.clone());
                    ere
                };
                let matcher = RegexMatcherBuilder::new()
                    .case_insensitive(case_insensitive)
                    .build(&regex_pat)
                    .map_err(|e| format!("sed: invalid pattern '{regex_pat}': {e}"))?;
                rules.push(SedRule {
                    addr,
                    action: SedAction::Sub {
                        matcher,
                        repl,
                        global,
                        nth,
                        print_on_match,
                    },
                });
                rem = &after_repl[flag_end..];
            }
            other => return Err(format!("sed: unsupported command '{other}'")),
        }
    }
    Ok(rules)
}

fn expand_sed_replacement(repl: &str, bytes: &[u8], caps: &impl Captures) -> String {
    let mut out = String::with_capacity(repl.len());
    let mut chars = repl.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '&' {
            if let Some(m) = caps.get(0) {
                out.push_str(&String::from_utf8_lossy(&bytes[m.start()..m.end()]));
            }
        } else if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('&') => out.push('&'),
                Some('\\') => out.push('\\'),
                Some(d) if d.is_ascii_digit() => {
                    let idx = (d as u8 - b'0') as usize;
                    if let Some(m) = caps.get(idx) {
                        out.push_str(&String::from_utf8_lossy(&bytes[m.start()..m.end()]));
                    }
                }
                Some(other) => out.push(other),
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn apply_sed_sub(
    line: &str,
    matcher: &grep_regex::RegexMatcher,
    caps: &mut grep_regex::RegexCaptures,
    repl: &str,
    global: bool,
    nth: Option<usize>,
) -> (String, bool) {
    let mut out = Vec::with_capacity(line.len());
    let mut last_end = 0usize;
    let mut matched = false;
    let mut occurrence = 0usize;
    let bytes = line.as_bytes();

    let _ = matcher.captures_iter(bytes, caps, |c| {
        let Some(full) = c.get(0) else {
            return false;
        };
        if full.start() < last_end || full.end() > bytes.len() {
            return false;
        }
        occurrence += 1;
        let should_replace = match nth {
            Some(n) if global => occurrence >= n,
            Some(n) => occurrence == n,
            None => true,
        };
        if should_replace {
            matched = true;
            out.extend_from_slice(&bytes[last_end..full.start()]);
            out.extend_from_slice(expand_sed_replacement(repl, bytes, c).as_bytes());
            last_end = full.end();
            global
        } else {
            true
        }
    });

    if !matched {
        return (line.to_string(), false);
    }
    out.extend_from_slice(&bytes[last_end..]);
    (String::from_utf8_lossy(&out).into_owned(), true)
}

pub(super) fn run_sed_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("sed", SED_FLAGS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(msg) => {
            let _ = stderr.write_line(&msg);
            return 2;
        }
    };
    let suppress_default = parsed.has("quiet");
    let extended = parsed.has("extended");
    let in_place = parsed.last_str("in_place").map(str::to_string);
    let mut scripts: Vec<String> = parsed.strs("expression").into_iter().map(str::to_string).collect();
    let mut pos_vec = parsed.into_positionals();
    // BSD `sed -i '' 's/a/b/' file` passes an empty string token as backup suffix after bare `-i`.
    if in_place.as_deref() == Some("") && pos_vec.first().is_some_and(|s| s.is_empty()) {
        let min_needed = if scripts.is_empty() { 3 } else { 2 };
        if pos_vec.len() >= min_needed {
            pos_vec.remove(0);
        }
    }
    let mut pos = pos_vec.into_iter();
    if scripts.is_empty() {
        if let Some(first_script) = pos.next() {
            scripts.push(first_script);
        }
    }
    let files: Vec<String> = pos.collect();

    if scripts.is_empty() {
        let _ = stderr.write_line("sed: missing script");
        return 2;
    }

    let mut rules = Vec::new();
    let mut last_regex: Option<String> = None;
    for sc in &scripts {
        match parse_sed_script(sc, extended, &mut last_regex) {
            Ok(mut r) => rules.append(&mut r),
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 2;
            }
        }
    }

    let apply_lines = |lines: Vec<String>, eol: &str, trailing_nl: bool| -> String {
        let total = lines.len();
        let mut out = String::new();
        let mut range_active = vec![false; rules.len()];
        let mut rule_caps: Vec<Option<grep_regex::RegexCaptures>> = rules
            .iter()
            .map(|r| match &r.action {
                SedAction::Sub { matcher, .. } => matcher.new_captures().ok(),
                _ => None,
            })
            .collect();
        for (idx, raw_line) in lines.into_iter().enumerate() {
            let lnum = idx + 1;
            let mut line = raw_line;
            let mut deleted = false;
            let mut quit = false;
            for (rule_idx, rule) in rules.iter().enumerate() {
                if !rule
                    .addr
                    .matches(lnum, total, &line, &mut range_active[rule_idx])
                {
                    continue;
                }
                match &rule.action {
                    SedAction::Print => {
                        out.push_str(&line);
                        out.push_str(eol);
                    }
                    SedAction::Delete => {
                        deleted = true;
                        break;
                    }
                    SedAction::Quit => {
                        quit = true;
                        break;
                    }
                    SedAction::Sub {
                        matcher,
                        repl,
                        global,
                        nth,
                        print_on_match,
                    } => {
                        if let Some(caps) = rule_caps[rule_idx].as_mut() {
                            let (new_line, changed) =
                                apply_sed_sub(&line, matcher, caps, repl, *global, *nth);
                            line = new_line;
                            if changed && *print_on_match {
                                out.push_str(&line);
                                out.push_str(eol);
                            }
                        }
                    }
                }
            }
            if !deleted && !suppress_default {
                out.push_str(&line);
                if lnum < total || trailing_nl {
                    out.push_str(eol);
                }
            }
            if quit {
                break;
            }
        }
        out
    };

    if let Some(backup_ext) = in_place {
        if files.is_empty() {
            let _ = stderr.write_line("sed: -i requires at least one file");
            return 2;
        }
        let mut code = 0;
        for f in &files {
            if is_null_device(f) {
                let _ = stderr.write_line(&format!("sed: couldn't edit {f}: not a regular file"));
                code = 2;
                continue;
            }
            if raw_implies_dir_target(f) {
                let _ = stderr.write_line(&format!("sed: {f}: Is a directory"));
                code = 2;
                continue;
            }
            let clean = match ctx.resolve_path(cwd, f, PathAccess::Write) {
                Ok(c) => c,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    code = 1;
                    continue;
                }
            };
            if let Err(e) = validate_safe_write_path_components(&clean, false) {
                let _ = stderr.write_line(&format!("sed: {f}: {e}"));
                code = 2;
                continue;
            }
            match std::fs::read(&clean) {
                Ok(raw_bytes) => {
                    let (decoded, src_enc) = crate::encoding::decode_bytes_smart_with_encoding(
                        &raw_bytes,
                        ctx.fallback_preference(),
                        true,
                    );
                    if let Err(msg) = crate::encoding::verify_lossless_source_roundtrip(
                        &raw_bytes,
                        &decoded,
                        src_enc,
                    ) {
                        let _ = stderr.write_line(&format!("sed: {f}: {msg}"));
                        code = 2;
                        continue;
                    }
                    let raw = decoded.text;
                    let eol = if raw.contains("\r\n") { "\r\n" } else { "\n" };
                    let trailing_nl = raw.is_empty() || raw.ends_with('\n');
                    let lines: Vec<String> = raw.lines().map(|l| l.to_string()).collect();
                    let updated = apply_lines(lines, eol, trailing_nl);
                    let encoded = match crate::encoding::encode_text_for_source(&updated, src_enc) {
                        Ok(b) => b,
                        Err(msg) => {
                            let _ = stderr.write_line(&format!("sed: {f}: {msg}"));
                            code = 2;
                            continue;
                        }
                    };
                    if !backup_ext.is_empty() {
                        let mut bak_os = clean.as_os_str().to_os_string();
                        bak_os.push(&backup_ext);
                        let bak_cand = PathBuf::from(bak_os);
                        let bak_path = match ctx.root {
                            Some(ref r) => {
                                match check_path_within_root_access(r, &bak_cand, PathAccess::Write) {
                                    Ok(b) => b,
                                    Err(msg) => {
                                        let _ = stderr.write_line(&msg);
                                        code = 1;
                                        continue;
                                    }
                                }
                            }
                            None => bak_cand,
                        };
                        if let Err(e) =
                            write_atomic_safe(&bak_path, &raw_bytes, ctx.root.as_deref(), true)
                        {
                            let _ = stderr.write_line(&format!("sed: {f}{backup_ext}: {e}"));
                            code = 2;
                            continue;
                        }
                    }
                    if let Err(e) =
                        write_atomic_safe(&clean, &encoded, ctx.root.as_deref(), true)
                    {
                        let _ = stderr.write_line(&format!("sed: {f}: {e}"));
                        code = if e.kind() == std::io::ErrorKind::PermissionDenied { 1 } else { 2 };
                    }
                }
                Err(e) => {
                    let _ = stderr.write_line(&format!("sed: {f}: {e}"));
                    code = 2;
                }
            }
        }
        return code;
    }

    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "sed", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let out = apply_lines(lines, "\n", true);
    if !out.is_empty() {
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

// ============================================================================
// Built-in: `diff` (Myers linear-space unified diff)
// ============================================================================

pub(super) const DIFF_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("unified", Some('u'), Some("unified")),
    FlagSpec::flag("new_file", Some('N'), Some("new-file")),
    FlagSpec::flag("brief", Some('q'), Some("brief")),
    FlagSpec::flag("ignore_case", Some('i'), Some("ignore-case")),
    FlagSpec::flag("ignore_space_change", Some('b'), Some("ignore-space-change")),
    FlagSpec::flag("ignore_all_space", Some('w'), Some("ignore-all-space")),
    FlagSpec::flag("strip_trailing_cr", None, Some("strip-trailing-cr")),
    FlagSpec::usize_range("context", Some('U'), None, 0, usize::MAX),
];

pub(super) struct DiffCommand {
    pub ctx: ExecCtx,
}

impl ShellCommand for DiffCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_diff_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

struct DiffFileLines {
    lines: Vec<String>,
    ends_with_newline: bool,
}

fn split_diff_lines(bytes: &[u8], ctx: &ExecCtx, strip_cr: bool) -> DiffFileLines {
    if bytes.is_empty() {
        return DiffFileLines {
            lines: Vec::new(),
            ends_with_newline: true,
        };
    }
    let decoded = crate::encoding::decode_bytes_smart(bytes, ctx.fallback_preference(), true);
    ctx.record_lossy_replacements(decoded.invalid_sequences);
    let text = decoded.text;
    let ends_with_newline = text.ends_with('\n');
    let mut lines: Vec<String> = text
        .split('\n')
        .map(|l| {
            if strip_cr {
                l.strip_suffix('\r').unwrap_or(l).to_string()
            } else {
                l.to_string()
            }
        })
        .collect();
    if ends_with_newline {
        lines.pop();
    }
    DiffFileLines {
        lines,
        ends_with_newline,
    }
}

fn adjust_ops_for_trailing_newline(
    ops: Vec<DiffOp>,
    a_len: usize,
    b_len: usize,
    a_nl: bool,
    b_nl: bool,
) -> Vec<DiffOp> {
    if a_nl == b_nl || a_len == 0 || b_len == 0 {
        return ops;
    }
    let mut out = Vec::with_capacity(ops.len() + 1);
    for op in ops {
        match op {
            DiffOp::Equal(ai, bi)
                if ((ai + 1 == a_len && !a_nl) || (bi + 1 == b_len && !b_nl))
                    && !(ai + 1 == a_len && !a_nl && bi + 1 == b_len && !b_nl) =>
            {
                out.push(DiffOp::Delete(ai));
                out.push(DiffOp::Insert(bi));
            }
            other => out.push(other),
        }
    }
    out
}

fn format_unified_hunks(
    a: &[String],
    b: &[String],
    a_nl: bool,
    b_nl: bool,
    ops: &[DiffOp],
    ctx: usize,
) -> String {
    let ctx = ctx.min(100_000);
    let change_indices: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(idx, op)| (!matches!(op, DiffOp::Equal(_, _))).then_some(idx))
        .collect();
    if change_indices.is_empty() {
        return String::new();
    }

    let mut groups: Vec<(usize, usize)> = Vec::new();
    for idx in change_indices {
        let start = idx.saturating_sub(ctx);
        let end = idx.saturating_add(ctx).saturating_add(1).min(ops.len());
        if let Some(last) = groups.last_mut() {
            if start <= last.1 {
                last.1 = end;
                continue;
            }
        }
        groups.push((start, end));
    }

    let mut out = String::new();
    let mut cursor = 0usize;
    let mut a_pos = 0usize;
    let mut b_pos = 0usize;

    for (g_start, g_end) in groups {
        for op in &ops[cursor..g_start] {
            match *op {
                DiffOp::Equal(_, _) => {
                    a_pos += 1;
                    b_pos += 1;
                }
                DiffOp::Delete(_) => a_pos += 1,
                DiffOp::Insert(_) => b_pos += 1,
            }
        }
        let a_before = a_pos;
        let b_before = b_pos;

        let slice = &ops[g_start..g_end];
        let mut a_start = None;
        let mut b_start = None;
        let mut a_count = 0usize;
        let mut b_count = 0usize;
        for op in slice {
            match *op {
                DiffOp::Equal(ai, bi) => {
                    if a_start.is_none() {
                        a_start = Some(ai + 1);
                    }
                    if b_start.is_none() {
                        b_start = Some(bi + 1);
                    }
                    a_count += 1;
                    b_count += 1;
                }
                DiffOp::Delete(ai) => {
                    if a_start.is_none() {
                        a_start = Some(ai + 1);
                    }
                    a_count += 1;
                }
                DiffOp::Insert(bi) => {
                    if b_start.is_none() {
                        b_start = Some(bi + 1);
                    }
                    b_count += 1;
                }
            }
        }
        a_pos += a_count;
        b_pos += b_count;
        cursor = g_end;

        let sa = if a_count == 0 {
            a_before
        } else {
            a_start.unwrap_or(a_before + 1)
        };
        let sb = if b_count == 0 {
            b_before
        } else {
            b_start.unwrap_or(b_before + 1)
        };
        out.push_str(&format!("@@ -{sa},{a_count} +{sb},{b_count} @@\n"));
        for op in slice {
            match *op {
                DiffOp::Equal(ai, bi) => {
                    out.push_str(&format!(" {}\n", a[ai]));
                    if (ai + 1 == a.len() && !a_nl) || (bi + 1 == b.len() && !b_nl) {
                        out.push_str("\\ No newline at end of file\n");
                    }
                }
                DiffOp::Delete(ai) => {
                    out.push_str(&format!("-{}\n", a[ai]));
                    if ai + 1 == a.len() && !a_nl {
                        out.push_str("\\ No newline at end of file\n");
                    }
                }
                DiffOp::Insert(bi) => {
                    out.push_str(&format!("+{}\n", b[bi]));
                    if bi + 1 == b.len() && !b_nl {
                        out.push_str("\\ No newline at end of file\n");
                    }
                }
            }
        }
    }
    out
}

pub(super) fn run_diff_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("diff", DIFF_FLAGS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(msg) => {
            let _ = stderr.write_line(&msg);
            return 2;
        }
    };
    let context_lines = parsed.last_usize("context").unwrap_or(3);
    let new_file = parsed.has("new_file");
    let brief = parsed.has("brief");
    let ignore_case = parsed.has("ignore_case");
    let ws_mode = if parsed.has("ignore_all_space") {
        diff::WhitespaceMode::IgnoreAllSpace
    } else if parsed.has("ignore_space_change") {
        diff::WhitespaceMode::IgnoreSpaceChange
    } else {
        diff::WhitespaceMode::Exact
    };
    let strip_cr = parsed.has("strip_trailing_cr") || ws_mode != diff::WhitespaceMode::Exact;
    let files = parsed.into_positionals();

    if files.len() != 2 {
        let _ = stderr.write_line("diff: expected 2 file arguments (usage: diff [-u] <file1> <file2>)");
        return 2;
    }

    if files[0] == "-" && files[1] == "-" {
        return 0;
    }

    let read_diff_input = |p: &str, stderr: &mut ShellPipeWriter| -> Result<DiffFileLines, i32> {
        if p == "-" {
            let mut buf = Vec::new();
            if let Err(e) = stdin.clone().pipe_to(&mut buf) {
                let _ = stderr.write_line(&format!("diff: {p}: {e}"));
                return Err(2);
            }
            return Ok(split_diff_lines(&buf, ctx, strip_cr));
        }
        if is_null_device(p) {
            // `/dev/null` / `NUL` is a virtual empty file (`diff -u /dev/null new`).
            return Ok(split_diff_lines(&[], ctx, strip_cr));
        }
        let full = match ctx.resolve_path(cwd, p, PathAccess::Read) {
            Ok(resolved) => resolved,
            Err(msg) => {
                let _ = stderr.write_line(&msg);
                return Err(1);
            }
        };
        match workspace_cache::global().read_file_verified(&full) {
            Ok(b) => Ok(split_diff_lines(&b, ctx, strip_cr)),
            Err(e) if new_file && e.kind() == std::io::ErrorKind::NotFound => Ok(DiffFileLines {
                lines: Vec::new(),
                ends_with_newline: true,
            }),
            Err(e) => {
                let _ = stderr.write_line(&format!("diff: {p}: {e}"));
                Err(2)
            }
        }
    };

    let a_file = match read_diff_input(&files[0], stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };
    let b_file = match read_diff_input(&files[1], stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let raw_ops =
        diff::compute_diff_ops_with_mode(&a_file.lines, &b_file.lines, ignore_case, ws_mode);
    let ops = if ws_mode != diff::WhitespaceMode::Exact {
        raw_ops
    } else {
        adjust_ops_for_trailing_newline(
            raw_ops,
            a_file.lines.len(),
            b_file.lines.len(),
            a_file.ends_with_newline,
            b_file.ends_with_newline,
        )
    };
    let differs = ops.iter().any(|op| !matches!(op, DiffOp::Equal(_, _)));
    if !differs {
        return 0;
    }

    if brief {
        let _ = stdout.write_line(&format!("Files {} and {} differ", files[0], files[1]));
        return 1;
    }

    let mut out = format!("--- {}\n+++ {}\n", files[0], files[1]);
    out.push_str(&format_unified_hunks(
        &a_file.lines,
        &b_file.lines,
        a_file.ends_with_newline,
        b_file.ends_with_newline,
        &ops,
        context_lines,
    ));
    let _ = stdout.write_all(out.as_bytes());
    1
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("fastsh_textops_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[tokio::test]
    async fn sort_ignore_case_orders_like_lowercase_compare() {
        let r = crate::shell::run_command("printf 'b\\nA\\na\\nB\\n_\\n' | sort -f", None, None)
            .await
            .unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        let lines: Vec<&str> = r.stdout.lines().collect();
        assert_eq!(lines.len(), 5, "{}", r.stdout);
        // `_` (0x5F) sorts before lowercase letters once case is folded.
        assert_eq!(lines[0], "_", "{}", r.stdout);
        assert!(lines[1].eq_ignore_ascii_case("a") && lines[2].eq_ignore_ascii_case("a"));
        assert!(lines[3].eq_ignore_ascii_case("b") && lines[4].eq_ignore_ascii_case("b"));
    }

    #[cfg(windows)]
    #[tokio::test]
    async fn diff_treats_dev_null_as_empty_operand() {
        let dir = temp_dir("diff_null");
        fs::write(dir.join("new.txt"), "hello\n").unwrap();
        let cwd_s = dir.to_string_lossy().into_owned();
        let r = crate::shell::run_command("diff -u /dev/null new.txt", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r.exit_code, 1, "{}", r.stderr);
        assert!(r.stderr.is_empty(), "{}", r.stderr);
        assert!(r.stdout.contains("--- /dev/null"), "{}", r.stdout);
        assert!(r.stdout.contains("+hello"), "{}", r.stdout);

        let r_rev = crate::shell::run_command("diff -u new.txt NUL", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_rev.exit_code, 1, "{}", r_rev.stderr);
        assert!(r_rev.stdout.contains("-hello"), "{}", r_rev.stdout);

        let r_same = crate::shell::run_command("diff /dev/null NUL", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_same.exit_code, 0, "{}", r_same.stderr);
        assert!(r_same.stdout.is_empty());
        let _ = fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn uniq_output_to_dev_null_discards_and_sed_in_place_rejects_it() {
        let dir = temp_dir("uniq_null");
        fs::write(dir.join("in.txt"), "a\na\nb\n").unwrap();
        let cwd_s = dir.to_string_lossy().into_owned();
        let r = crate::shell::run_command("uniq in.txt /dev/null", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert!(r.stdout.is_empty());
        assert!(!dir.join("dev").exists());

        let r_sed = crate::shell::run_command("sed -i s/a/b/ /dev/null", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_ne!(r_sed.exit_code, 0);
        assert!(r_sed.stderr.contains("not a regular file"), "{}", r_sed.stderr);
        let _ = fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn uniq_in_place_preserves_encoding_and_refuses_lossy_rewrite() {
        let dir = temp_dir("uniq_inplace");
        let cwd_s = dir.to_string_lossy().into_owned();

        // UTF-8 + CRLF round-trips exactly.
        fs::write(dir.join("s.txt"), "x\r\nx\r\ny\r\n").unwrap();
        let r = crate::shell::run_command("uniq s.txt s.txt", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert_eq!(fs::read(dir.join("s.txt")).unwrap(), b"x\r\ny\r\n");

        // Same file spelled differently is still detected as in-place.
        fs::write(dir.join("t.txt"), "q\nq\n").unwrap();
        let r_alias = crate::shell::run_command("uniq t.txt ./T.TXT", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_alias.exit_code, 0, "{}", r_alias.stderr);
        assert_eq!(fs::read(dir.join("t.txt")).unwrap(), b"q\n");

        // Invalid UTF-8 (lone 0xFF) must never be replaced with U+FFFD.
        let bad: &[u8] = b"a\xff\na\xff\nb\n";
        fs::write(dir.join("bad.txt"), bad).unwrap();
        let r_bad = crate::shell::run_command("uniq bad.txt bad.txt", Some(&cwd_s), None)
            .await
            .unwrap();
        let after = fs::read(dir.join("bad.txt")).unwrap();
        assert!(
            !after.windows(3).any(|w| w == "\u{fffd}".as_bytes()),
            "U+FFFD leaked into in-place uniq output: {after:?} (exit {}, err {})",
            r_bad.exit_code,
            r_bad.stderr
        );
        if r_bad.exit_code != 0 {
            assert_eq!(after, bad, "refused rewrite must leave the file untouched");
            assert!(r_bad.stderr.contains("refusing"), "{}", r_bad.stderr);
        } else {
            // A lossless legacy code page round-trips the raw byte exactly.
            assert_eq!(after, b"a\xff\nb\n", "lossless rewrite must keep raw bytes");
        }
        let _ = fs::remove_dir_all(&dir);
    }
}
