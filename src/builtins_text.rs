use std::borrow::Cow;
use std::collections::{HashMap, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::Arc;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use deno_task_shell::{ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader, ShellPipeWriter};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use grep_matcher::Matcher;
use grep_regex::RegexMatcherBuilder;
use ignore::WalkBuilder;

use crate::args::{FlagSpec, ParseOptions, PosixArgParser};
use crate::output;
use crate::runner;
use crate::shell::{
    arg_strings, dispatch_subcommand, format_path_display, lookup_env_ci, raw_implies_dir_target,
    read_text_inputs, stdin_is_connected, utc_ymdhms_from_secs,
    validate_safe_write_path_components, write_pipes_async, ExecCtx, ExecStats, PathAccess,
    RegexClassState,
};
use crate::workspace_cache;

const MAX_FMT_WIDTH: usize = 4096;

fn pipe_bytes(stdout: &mut ShellPipeWriter, stderr: &mut ShellPipeWriter, out: &[u8], err: &[u8]) {
    if !out.is_empty() {
        let _ = stdout.write_all(out);
    }
    if !err.is_empty() {
        let _ = stderr.write_all(err);
    }
}

// ============================================================================
// `cut`
// ============================================================================

pub struct CutCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for CutCommand {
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
                run_cut_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

#[derive(Clone)]
struct RangeSpec {
    ranges: Vec<(usize, Option<usize>)>, // 1-based inclusive
}

impl RangeSpec {
    fn parse(spec: &str) -> Result<Self, String> {
        let mut ranges = Vec::new();
        for part in spec.split(',') {
            let p = part.trim();
            if p.is_empty() {
                return Err(format!("cut: invalid range '{spec}'"));
            }
            if let Some((a, b)) = p.split_once('-') {
                let a_tr = a.trim();
                let b_tr = b.trim();
                if a_tr.is_empty() && b_tr.is_empty() {
                    return Err(format!("cut: invalid range '{spec}'"));
                }
                let start = if a_tr.is_empty() {
                    1
                } else {
                    let v = a_tr
                        .parse::<usize>()
                        .map_err(|_| format!("cut: invalid range '{spec}'"))?;
                    if v == 0 {
                        return Err(format!("cut: fields and positions are numbered from 1: '{spec}'"));
                    }
                    v
                };
                let end = if b_tr.is_empty() {
                    None
                } else {
                    let v = b_tr
                        .parse::<usize>()
                        .map_err(|_| format!("cut: invalid range '{spec}'"))?;
                    if v == 0 {
                        return Err(format!("cut: fields and positions are numbered from 1: '{spec}'"));
                    }
                    if v < start {
                        return Err(format!("cut: invalid decreasing range '{spec}'"));
                    }
                    Some(v)
                };
                ranges.push((start, end));
            } else {
                let idx = p
                    .parse::<usize>()
                    .map_err(|_| format!("cut: invalid range '{spec}'"))?;
                if idx == 0 {
                    return Err(format!("cut: fields and positions are numbered from 1: '{spec}'"));
                }
                ranges.push((idx, Some(idx)));
            }
        }
        Ok(Self { ranges })
    }

    fn contains(&self, pos_1based: usize) -> bool {
        self.ranges
            .iter()
            .any(|&(s, e)| pos_1based >= s && e.map(|hi| pos_1based <= hi).unwrap_or(true))
    }
}

fn read_raw_inputs(
    files: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: &ShellPipeReader,
    cmd_name: &str,
    stderr: &mut ShellPipeWriter,
) -> Result<Vec<Arc<Vec<u8>>>, i32> {
    let targets = if files.is_empty() {
        vec!["-".to_string()]
    } else {
        files.to_vec()
    };
    let mut out = Vec::with_capacity(targets.len());
    for f in targets {
        let data: Arc<Vec<u8>> = if f == "-" {
            let mut buf = Vec::new();
            if let Err(e) = stdin.clone().pipe_to(&mut buf) {
                let _ = stderr.write_line(&format!("{cmd_name}: {f}: {e}"));
                return Err(2);
            }
            Arc::new(buf)
        } else if crate::shell::fence::is_null_device(&f) {
            Arc::new(Vec::new())
        } else {
            let full = match ctx.resolve_path(cwd, &f, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    return Err(1);
                }
            };
            match workspace_cache::global().read_file_verified(&full) {
                Ok(b) => b,
                Err(e) => {
                    let _ = stderr.write_line(&format!("{cmd_name}: {f}: {e}"));
                    return Err(2);
                }
            }
        };
        out.push(data);
    }
    Ok(out)
}

pub(crate) const CUT_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("only_delimited", Some('s'), Some("only-delimited")),
    FlagSpec::flag("complement", None, Some("complement")),
    FlagSpec::str("delimiter", Some('d'), Some("delimiter")),
    FlagSpec::str("fields", Some('f'), Some("fields")),
    FlagSpec::str("chars", Some('c'), Some("characters")),
    FlagSpec::str("bytes", Some('b'), Some("bytes")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_cut_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("cut", CUT_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "cut",
            "[OPTIONS] [FILE...]",
            "Print selected parts of lines from each FILE or stdin.",
            CUT_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let delim = parsed
        .last_str("delimiter")
        .and_then(|v| v.chars().next())
        .unwrap_or('\t');
    let only_delimited = parsed.has("only_delimited");
    let complement = parsed.has("complement");
    let mode = parsed.last_of(&["fields", "chars", "bytes"]);
    let fields = match parsed.last_str("fields") {
        Some(v) => match RangeSpec::parse(v) {
            Ok(r) => Some(r),
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 1;
            }
        },
        None => None,
    };
    let chars_spec = match parsed.last_str("chars") {
        Some(v) => match RangeSpec::parse(v) {
            Ok(r) => Some(r),
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 1;
            }
        },
        None => None,
    };
    let bytes_spec = match parsed.last_str("bytes") {
        Some(v) => match RangeSpec::parse(v) {
            Ok(r) => Some(r),
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 1;
            }
        },
        None => None,
    };
    let files = parsed.into_positionals();

    let Some(active_mode) = mode else {
        let _ = stderr.write_line("cut: specify -f <fields>, -c <chars>, or -b <bytes>");
        return 1;
    };

    let mut out_bytes = Vec::new();
    if active_mode == "bytes" {
        if let Some(ref spec) = bytes_spec {
            let raw_chunks = match read_raw_inputs(&files, cwd, ctx, &stdin, "cut", stderr) {
                Ok(c) => c,
                Err(c) => return c,
            };
            for buf in raw_chunks {
                if buf.is_empty() {
                    continue;
                }
                let mut start = 0usize;
                while start < buf.len() {
                    let end = memchr::memchr(b'\n', &buf[start..])
                        .map(|off| start + off)
                        .unwrap_or(buf.len());
                    let line = &buf[start..end];
                    for (idx, &b) in line.iter().enumerate() {
                        if spec.contains(idx + 1) ^ complement {
                            out_bytes.push(b);
                        }
                    }
                    out_bytes.push(b'\n');
                    if end == buf.len() {
                        break;
                    }
                    start = end + 1;
                }
            }
        }
        pipe_bytes(stdout, stderr, &out_bytes, b"");
        return 0;
    }

    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "cut", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    for line in lines {
        let clean = line.trim_end_matches('\r');
        match active_mode {
            "chars" => {
                if let Some(ref spec) = chars_spec {
                    let mut tmp = [0u8; 4];
                    for (idx, ch) in clean.chars().enumerate() {
                        if spec.contains(idx + 1) ^ complement {
                            out_bytes.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
                        }
                    }
                    out_bytes.push(b'\n');
                }
            }
            _ => {
                if let Some(ref spec) = fields {
                    if !clean.contains(delim) {
                        if !only_delimited {
                            out_bytes.extend_from_slice(clean.as_bytes());
                            out_bytes.push(b'\n');
                        }
                        continue;
                    }
                    let mut picked = Vec::new();
                    for (idx, part) in clean.split(delim).enumerate() {
                        if spec.contains(idx + 1) ^ complement {
                            picked.push(part);
                        }
                    }
                    out_bytes.extend_from_slice(picked.join(&delim.to_string()).as_bytes());
                    out_bytes.push(b'\n');
                }
            }
        }
    }
    pipe_bytes(stdout, stderr, &out_bytes, b"");
    0
}

// ============================================================================
// `tr`
// ============================================================================

pub struct TrCommand {
    pub stats: Arc<ExecStats>,
}

impl ShellCommand for TrCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        async move {
            let args = arg_strings(&context.args);
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || run_tr_sync(&args, stdin, &mut stdout, &mut stderr))
                .await
                .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn parse_tr_atom(bytes: &[u8], i: &mut usize) -> u8 {
    if bytes[*i] == b'\\' && *i + 1 < bytes.len() {
        *i += 1;
        match bytes[*i] {
            b'a' => {
                *i += 1;
                0x07
            }
            b'b' => {
                *i += 1;
                0x08
            }
            b'f' => {
                *i += 1;
                0x0c
            }
            b'n' => {
                *i += 1;
                b'\n'
            }
            b'r' => {
                *i += 1;
                b'\r'
            }
            b't' => {
                *i += 1;
                b'\t'
            }
            b'v' => {
                *i += 1;
                0x0b
            }
            b'\\' => {
                *i += 1;
                b'\\'
            }
            d @ b'0'..=b'7' => {
                let max_extra = if d <= b'3' { 2 } else { 1 };
                let mut val = (d - b'0') as u16;
                *i += 1;
                for _ in 0..max_extra {
                    if *i < bytes.len() && matches!(bytes[*i], b'0'..=b'7') {
                        val = val * 8 + (bytes[*i] - b'0') as u16;
                        *i += 1;
                    } else {
                        break;
                    }
                }
                val as u8
            }
            other => {
                *i += 1;
                other
            }
        }
    } else {
        let b = bytes[*i];
        *i += 1;
        b
    }
}

fn expand_tr_set(spec: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let bytes = spec.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let rest = &bytes[i..];
        let class_hit: Option<(usize, &[u8])> = if rest.starts_with(b"[:lower:]") {
            out.extend(b'a'..=b'z');
            Some((9, &[]))
        } else if rest.starts_with(b"[:upper:]") {
            out.extend(b'A'..=b'Z');
            Some((9, &[]))
        } else if rest.starts_with(b"[:digit:]") {
            out.extend(b'0'..=b'9');
            Some((9, &[]))
        } else if rest.starts_with(b"[:alpha:]") {
            out.extend(b'A'..=b'Z');
            out.extend(b'a'..=b'z');
            Some((9, &[]))
        } else if rest.starts_with(b"[:alnum:]") {
            out.extend((0u8..=127).filter(|b| b.is_ascii_alphanumeric()));
            Some((9, &[]))
        } else if rest.starts_with(b"[:xdigit:]") {
            out.extend((0u8..=127).filter(|b| b.is_ascii_hexdigit()));
            Some((10, &[]))
        } else if rest.starts_with(b"[:blank:]") {
            out.extend(*b"\t ");
            Some((9, &[]))
        } else if rest.starts_with(b"[:space:]") {
            out.extend(*b"\t\n\x0b\x0c\r ");
            Some((9, &[]))
        } else if rest.starts_with(b"[:cntrl:]") {
            out.extend(0u8..=31);
            out.push(127);
            Some((9, &[]))
        } else if rest.starts_with(b"[:punct:]") {
            out.extend((0u8..=127).filter(|b| b.is_ascii_punctuation()));
            Some((9, &[]))
        } else if rest.starts_with(b"[:print:]") {
            out.extend(0x20u8..=0x7e);
            Some((9, &[]))
        } else if rest.starts_with(b"[:graph:]") {
            out.extend(0x21u8..=0x7e);
            Some((9, &[]))
        } else {
            None
        };
        if let Some((advance, _)) = class_hit {
            i += advance;
            continue;
        }

        let actual = parse_tr_atom(bytes, &mut i);
        if i < bytes.len() && bytes[i] == b'-' && i + 1 < bytes.len() && !bytes[i + 1..].starts_with(b"[:") {
            i += 1;
            let end_b = parse_tr_atom(bytes, &mut i);
            if actual > end_b {
                return Err(format!(
                    "tr: range-endpoints of '{}-{}' are in reverse collating sequence order",
                    actual as char, end_b as char
                ));
            }
            out.extend(actual..=end_b);
            continue;
        }
        out.push(actual);
    }
    Ok(out)
}

pub(crate) const TR_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("delete", Some('d'), Some("delete")),
    FlagSpec::flag("squeeze", Some('s'), Some("squeeze-repeats")),
    FlagSpec::flag("complement", Some('c'), Some("complement")),
    FlagSpec::flag("complement", Some('C'), None),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_tr_sync(
    args: &[String],
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("tr", TR_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "tr",
            "[OPTIONS] SET1 [SET2]",
            "Translate, squeeze, or delete bytes from standard input.",
            TR_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let delete = parsed.has("delete");
    let squeeze = parsed.has("squeeze");
    let complement = parsed.has("complement");
    let sets = parsed.into_positionals();
    if sets.is_empty() {
        let _ = stderr.write_line("tr: missing set1");
        return 1;
    }

    let set1_raw = match expand_tr_set(&sets[0]) {
        Ok(v) => v,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    let set2 = match sets.get(1) {
        Some(s) => match expand_tr_set(s) {
            Ok(v) => v,
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 1;
            }
        },
        None => Vec::new(),
    };

    let mut raw = Vec::new();
    if let Err(e) = stdin.pipe_to(&mut raw) {
        let _ = stderr.write_line(&format!("tr: {e}"));
        return 1;
    }

    let mut set1_mask = [false; 256];
    for &b in &set1_raw {
        set1_mask[b as usize] = true;
    }
    let effective_set1: Vec<u8> = if complement {
        (0u8..=255).filter(|&b| !set1_mask[b as usize]).collect()
    } else {
        set1_raw
    };

    let mut delete_mask = [false; 256];
    if delete {
        for &b in &effective_set1 {
            delete_mask[b as usize] = true;
        }
    }

    let mut trans_map: [u8; 256] = std::array::from_fn(|i| i as u8);
    if !delete && !set2.is_empty() {
        let last_s2 = set2[set2.len() - 1];
        for (idx, &b) in effective_set1.iter().enumerate() {
            trans_map[b as usize] = set2.get(idx).copied().unwrap_or(last_s2);
        }
    }

    let mut squeeze_mask = [false; 256];
    if squeeze {
        if !set2.is_empty() {
            for &b in &set2 {
                squeeze_mask[b as usize] = true;
            }
        } else if !delete {
            for &b in &effective_set1 {
                squeeze_mask[b as usize] = true;
            }
        }
    }

    let mut out = Vec::with_capacity(raw.len());
    let mut last_out: Option<u8> = None;
    for &b in &raw {
        if delete && delete_mask[b as usize] {
            continue;
        }
        let mapped = trans_map[b as usize];
        if squeeze && squeeze_mask[mapped as usize] && last_out == Some(mapped) {
            continue;
        }
        out.push(mapped);
        last_out = Some(mapped);
    }

    pipe_bytes(stdout, stderr, &out, b"");
    0
}

// ============================================================================
// `tee` (`--root` guarded)
// ============================================================================

pub struct TeeCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for TeeCommand {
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
                run_tee_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const TEE_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("append", Some('a'), Some("append")),
    FlagSpec::flag("ignore_interrupts", Some('i'), Some("ignore-interrupts")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_tee_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("tee", TEE_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "tee",
            "[OPTIONS] [FILE...]",
            "Copy standard input to each FILE, and also to standard output.",
            TEE_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let append = parsed.has("append");
    let files = parsed.into_positionals();
    let mut data = Vec::new();
    if let Err(e) = stdin.pipe_to(&mut data) {
        let _ = stderr.write_line(&format!("tee: {e}"));
        return 1;
    }
    let _ = stdout.write_all(&data);
    let mut code = 0;
    for f in files {
        if raw_implies_dir_target(&f) {
            let _ = stderr.write_line(&format!("tee: {f}: Is a directory"));
            code = 1;
            continue;
        }
        let clean = match ctx.resolve_path(cwd, &f, PathAccess::Write) {
            Ok(c) => c,
            Err(msg) => {
                let _ = stderr.write_line(&msg);
                code = 1;
                continue;
            }
        };
        if let Err(e) = validate_safe_write_path_components(&clean, true) {
            let _ = stderr.write_line(&format!("tee: {f}: {e}"));
            code = 1;
            continue;
        }
        let res = if append {
            OpenOptions::new().create(true).append(true).open(&clean)
        } else {
            File::create(&clean)
        };
        match res.and_then(|mut file| file.write_all(&data)) {
            Ok(()) => workspace_cache::global().invalidate_file_mutation(&clean, true),
            Err(e) => {
                let _ = stderr.write_line(&format!("tee: {f}: {e}"));
                code = 1;
            }
        }
    }
    code
}

// ============================================================================
// `xargs` (parallel + in-process built-in fast path)
// ============================================================================

pub struct XargsCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for XargsCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env = context.state.env_vars().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_xargs_sync(&args, &cwd, &env, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn split_xargs_items(
    bytes: &[u8],
    null_sep: bool,
    line_mode: bool,
    ctx: &ExecCtx,
) -> Vec<String> {
    let pref = ctx.fallback_preference();
    if null_sep {
        return bytes
            .split(|&b| b == 0)
            .filter(|seg| !seg.is_empty())
            .map(|seg| {
                let dec = crate::encoding::decode_bytes_smart(seg, pref, true);
                ctx.record_lossy_replacements(dec.invalid_sequences);
                dec.text
            })
            .collect();
    }
    let dec = crate::encoding::decode_bytes_smart(bytes, pref, true);
    ctx.record_lossy_replacements(dec.invalid_sequences);
    let raw = dec.text;
    if line_mode {
        return raw
            .lines()
            .map(|l| l.trim_end_matches('\r'))
            .filter(|l| !l.trim().is_empty())
            .map(|l| l.to_string())
            .collect();
    }
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    let mut chars = raw.chars().peekable();
    while let Some(ch) = chars.next() {
        if let Some(q) = quote {
            if ch == q {
                quote = None;
            } else if ch == '\\' && q == '"' {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
            } else {
                cur.push(ch);
            }
        } else if ch == '\'' || ch == '"' {
            quote = Some(ch);
        } else if ch.is_whitespace() {
            if !cur.is_empty() {
                items.push(std::mem::take(&mut cur));
            }
        } else if ch == '\\' {
            if let Some(n) = chars.next() {
                cur.push(n);
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        items.push(cur);
    }
    items
}

fn chunk_xargs_args(base_args: &[String], items: &[String], max_args: Option<usize>) -> Vec<Vec<String>> {
    const CMDLINE_BUDGET_BYTES: usize = 16_384;
    let base_bytes: usize = base_args.iter().map(|s| s.len() + 3).sum();
    let max_n = max_args.unwrap_or(4096);
    let mut out = Vec::new();
    let mut cur = base_args.to_vec();
    let mut cur_bytes = base_bytes;
    let mut cur_count = 0usize;

    for item in items {
        let item_bytes = item.len() + 3;
        if cur_count > 0 && (cur_count >= max_n || cur_bytes + item_bytes > CMDLINE_BUDGET_BYTES) {
            out.push(std::mem::replace(&mut cur, base_args.to_vec()));
            cur_bytes = base_bytes;
            cur_count = 0;
        }
        cur.push(item.clone());
        cur_bytes += item_bytes;
        cur_count += 1;
    }
    if cur_count > 0 {
        out.push(cur);
    }
    out
}

pub(crate) const XARGS_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("null", Some('0'), Some("null")),
    FlagSpec::flag("no_run_empty", Some('r'), Some("no-run-if-empty")),
    FlagSpec::flag("trace", Some('t'), Some("verbose")),
    FlagSpec::usize_range("max_args", Some('n'), Some("max-args"), 1, usize::MAX),
    FlagSpec::usize_range("max_procs", Some('P'), Some("max-procs"), 0, usize::MAX),
    FlagSpec::str("replace", Some('I'), Some("replace")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_xargs_sync(
    args: &[String],
    cwd: &Path,
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse(
        "xargs",
        XARGS_SPECS,
        args,
        ParseOptions {
            stop_at_first_positional: true,
            ..Default::default()
        },
    ) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "xargs",
            "[OPTIONS] [COMMAND [INITIAL-ARGS...]]",
            "Build and execute command lines from standard input.",
            XARGS_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
        return 124;
    }
    let null_sep = parsed.has("null");
    let no_run_empty = parsed.has("no_run_empty");
    let trace = parsed.has("trace");
    let max_args = parsed.last_usize("max_args");
    let replace_str = parsed.last_str("replace").map(str::to_string);
    if replace_str.as_deref() == Some("") {
        let _ = stderr.write_line("xargs: replace-str must not be empty");
        return 1;
    }
    let max_procs: usize = match parsed.last_usize("max_procs") {
        Some(0) => std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .clamp(1, 16),
        Some(n) => n.clamp(1, 16),
        None => 1,
    };
    let pos = parsed.into_positionals();

    let mut data = Vec::new();
    if let Err(e) = stdin.pipe_to(&mut data) {
        let _ = stderr.write_line(&format!("xargs: {e}"));
        return 1;
    }
    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
        return 124;
    }
    let items = split_xargs_items(&data, null_sep, replace_str.is_some(), ctx);
    let (cmd_name, base_args): (String, Vec<String>) = if let Some(first) = pos.first() {
        (first.clone(), pos[1..].to_vec())
    } else if let Some(ref repl) = replace_str {
        ("echo".to_string(), vec![repl.clone()])
    } else {
        ("echo".to_string(), Vec::new())
    };

    let format_trace = |c: &str, inv_args: &[String]| -> String {
        let mut line = String::from(c);
        for a in inv_args {
            line.push(' ');
            line.push_str(a);
        }
        line.push('\n');
        line
    };

    if items.is_empty() {
        if no_run_empty || replace_str.is_some() {
            return 0;
        }
        if trace {
            let _ = stderr.write_all(format_trace(&cmd_name, &base_args).as_bytes());
        }
        let (code, o, e, used_ext) = dispatch_subcommand(&cmd_name, &base_args, cwd, env, ctx, None);
        if used_ext {
            ctx.stats.used_external.store(true, Ordering::Relaxed);
        }
        pipe_bytes(stdout, stderr, o.as_bytes(), e.as_bytes());
        return if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            124
        } else {
            code
        };
    }

    let invocations: Vec<(String, Vec<String>)> = if let Some(ref repl) = replace_str {
        items
            .into_iter()
            .map(|item| {
                let c = cmd_name.replace(repl, &item);
                let a = base_args
                    .iter()
                    .map(|arg| arg.replace(repl, &item))
                    .collect::<Vec<_>>();
                (c, a)
            })
            .collect()
    } else {
        chunk_xargs_args(&base_args, &items, max_args)
            .into_iter()
            .map(|a| (cmd_name.clone(), a))
            .collect()
    };

    let mut overall_code = 0;
    if max_procs <= 1 || invocations.len() <= 1 {
        for (inv_cmd, inv_args) in invocations {
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return 124;
            }
            if trace {
                let _ = stderr.write_all(format_trace(&inv_cmd, &inv_args).as_bytes());
            }
            let (code, o, e, used_ext) = dispatch_subcommand(&inv_cmd, &inv_args, cwd, env, ctx, None);
            if used_ext {
                ctx.stats.used_external.store(true, Ordering::Relaxed);
            }
            pipe_bytes(stdout, stderr, o.as_bytes(), e.as_bytes());
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return 124;
            }
            if code != 0 {
                overall_code = code;
            }
        }
    } else {
        let workers = max_procs.min(invocations.len());
        let queue = parking_lot::Mutex::new(invocations.into_iter().enumerate().collect::<VecDeque<_>>());
        let results = parking_lot::Mutex::new(Vec::<(usize, i32, String, String, bool)>::new());
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                        break;
                    }
                    let next = queue.lock().pop_front();
                    let Some((idx, (inv_cmd, inv_args))) = next else { break };
                    let trace_prefix = if trace {
                        format_trace(&inv_cmd, &inv_args)
                    } else {
                        String::new()
                    };
                    let (code, o, e, used_ext) =
                        dispatch_subcommand(&inv_cmd, &inv_args, cwd, env, ctx, None);
                    let combined_err = if trace_prefix.is_empty() {
                        e
                    } else {
                        format!("{trace_prefix}{e}")
                    };
                    results.lock().push((idx, code, o, combined_err, used_ext));
                });
            }
        });
        let mut done = results.into_inner();
        done.sort_by_key(|r| r.0);
        for (_, code, o, e, used_ext) in done {
            if used_ext {
                ctx.stats.used_external.store(true, Ordering::Relaxed);
            }
            pipe_bytes(stdout, stderr, o.as_bytes(), e.as_bytes());
            if code != 0 {
                overall_code = code;
            }
        }
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return 124;
        }
    }
    overall_code
}

// ============================================================================
// `nl`, `stat`, `du`, `basename`, `dirname`, `realpath`, `touch`, `printf`, `which`, `env`, `fold`
// ============================================================================

pub struct NlCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for NlCommand {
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
                run_nl_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) const NL_SPECS: &[FlagSpec] = &[
    FlagSpec::str("body_numbering", Some('b'), Some("body-numbering")),
    FlagSpec::usize_range("width", Some('w'), Some("number-width"), 1, usize::MAX),
    FlagSpec::str("sep", Some('s'), Some("number-separator")),
    FlagSpec::usize_range("start", Some('v'), Some("starting-line-number"), 0, usize::MAX),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_nl_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("nl", NL_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "nl",
            "[OPTIONS] [FILE...]",
            "Number lines of files or standard input.",
            NL_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let number_empty = match parsed.last_str("body_numbering") {
        None | Some("t") => false,
        Some("a") => true,
        Some(other) => {
            let _ = stderr.write_line(&format!("nl: invalid body numbering style '{other}' (expected a or t)"));
            return 1;
        }
    };
    let width = parsed.last_usize("width").unwrap_or(6).min(MAX_FMT_WIDTH);
    let sep = parsed.last_str("sep").unwrap_or("\t").to_string();
    let start_num = parsed.last_usize("start").unwrap_or(1);
    let files = parsed.into_positionals();
    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "nl", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };
    let width = width.clamp(1, MAX_FMT_WIDTH);
    let mut out = String::new();
    let mut num = start_num;
    for line in lines {
        let clean = line.trim_end_matches('\r');
        if !number_empty && clean.trim().is_empty() {
            out.push_str(&format!("{:>width$}{sep}{clean}\n", ""));
        } else {
            out.push_str(&format!("{num:>width$}{sep}{clean}\n"));
            num += 1;
        }
    }
    pipe_bytes(stdout, stderr, out.as_bytes(), b"");
    0
}

pub struct StatCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for StatCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                let (c, out, err) = run_stat_sync(&args, &cwd, &ctx);
                pipe_bytes(&mut stdout, &mut stderr, out.as_bytes(), err.as_bytes());
                c
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) const STAT_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("lines", Some('l'), Some("lines")),
    FlagSpec::str("format", Some('c'), Some("format")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

fn system_time_epoch_secs(res: std::io::Result<SystemTime>) -> u64 {
    res.ok()
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn format_stat_line(
    fmt: &str,
    display_name: &str,
    meta: Option<&fs::Metadata>,
    is_symlink: bool,
) -> String {
    // `meta == None` is the virtual null device (`/dev/null`, `NUL`): an empty
    // world-writable character device, reported without touching the host FS.
    let (len, is_dir, is_file, readonly) = match meta {
        Some(m) => (m.len(), m.is_dir(), m.is_file(), m.permissions().readonly()),
        None => (0, false, false, false),
    };
    let epoch = |f: fn(&fs::Metadata) -> std::io::Result<SystemTime>| {
        meta.map_or(0, |m| system_time_epoch_secs(f(m)))
    };
    let mut out = String::new();
    let mut chars = fmt.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '%' {
            match chars.next() {
                Some('%') => out.push('%'),
                Some('s') => out.push_str(&len.to_string()),
                Some('n') => out.push_str(display_name),
                Some('N') => {
                    out.push('\'');
                    out.push_str(display_name);
                    out.push('\'');
                }
                Some('F') => {
                    let desc = if meta.is_none() {
                        "character special file"
                    } else if is_symlink {
                        "symbolic link"
                    } else if is_dir {
                        "directory"
                    } else if is_file {
                        "regular file"
                    } else {
                        "other"
                    };
                    out.push_str(desc);
                }
                Some('Y') => out.push_str(&epoch(fs::Metadata::modified).to_string()),
                Some('X') => out.push_str(&epoch(fs::Metadata::accessed).to_string()),
                Some('Z') | Some('W') => out.push_str(&epoch(fs::Metadata::created).to_string()),
                Some('b') => out.push_str(&len.div_ceil(512).to_string()),
                Some('B') => out.push_str("512"),
                Some('a') => {
                    let mode = if meta.is_none() {
                        "666"
                    } else if readonly {
                        "444"
                    } else if is_dir {
                        "755"
                    } else {
                        "644"
                    };
                    out.push_str(mode);
                }
                Some('A') => {
                    let perm = if meta.is_none() {
                        "crw-rw-rw-"
                    } else if is_symlink {
                        "lrwxrwxrwx"
                    } else if is_dir {
                        if readonly {
                            "dr-xr-xr-x"
                        } else {
                            "drwxr-xr-x"
                        }
                    } else if readonly {
                        "-r--r--r--"
                    } else {
                        "-rw-r--r--"
                    };
                    out.push_str(perm);
                }
                Some(other) => {
                    out.push('%');
                    out.push(other);
                }
                None => out.push('%'),
            }
        } else if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out.push('\n');
    out
}

pub(crate) fn run_stat_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("stat", STAT_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "stat",
                "[OPTIONS] FILE...",
                "Display file or directory metadata.",
                STAT_SPECS,
            ),
            String::new(),
        );
    }
    let show_lines = parsed.has("lines");
    let custom_fmt = parsed.last_str("format").map(str::to_string);
    let paths = parsed.into_positionals();
    if paths.is_empty() {
        return (1, String::new(), "stat: missing operand\n".to_string());
    }
    let mut code = 0;
    let mut out = String::new();
    let mut err = String::new();
    for p in paths {
        if crate::shell::fence::is_null_device(&p) {
            // Never `symlink_metadata("NUL")` (`os error 1`) or fence-join it.
            match custom_fmt {
                Some(ref fmt) => out.push_str(&format_stat_line(fmt, &p, None, false)),
                None if show_lines => out.push_str(&format!("{p}\tchar\t0\t0 lines\n")),
                None => out.push_str(&format!("{p}\tchar\t0 bytes\n")),
            }
            continue;
        }
        let full = match ctx.resolve_path(cwd, &p, PathAccess::Read) {
            Ok(f) => f,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        let is_symlink = fs::symlink_metadata(&full)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false);
        match fs::metadata(&full) {
            Ok(meta) => {
                if let Some(ref fmt) = custom_fmt {
                    out.push_str(&format_stat_line(fmt, &p, Some(&meta), is_symlink));
                } else {
                    let kind = if meta.is_dir() {
                        "dir"
                    } else if meta.is_file() {
                        "file"
                    } else {
                        "other"
                    };
                    if show_lines && meta.is_file() {
                        let lines = workspace_cache::global()
                            .read_file_verified(&full)
                            .map(|b| {
                                if b.is_empty() {
                                    0
                                } else {
                                    let nl = memchr::memchr_iter(b'\n', &b).count();
                                    if b.ends_with(b"\n") { nl } else { nl + 1 }
                                }
                            })
                            .unwrap_or(0);
                        out.push_str(&format!("{p}\t{kind}\t{}\t{lines} lines\n", meta.len()));
                    } else {
                        out.push_str(&format!("{p}\t{kind}\t{} bytes\n", meta.len()));
                    }
                }
            }
            Err(e) => {
                err.push_str(&format!("stat: {p}: {e}\n"));
                code = 1;
            }
        }
    }
    (code, out, err)
}

pub struct DuCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for DuCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                let (c, out, err) = run_du_sync(&args, &cwd, &ctx);
                pipe_bytes(&mut stdout, &mut stderr, out.as_bytes(), err.as_bytes());
                c
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) const DU_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("summarize", Some('s'), Some("summarize")),
    FlagSpec::flag("human", Some('h'), Some("human-readable")),
    FlagSpec::usize_range("max_depth", Some('d'), Some("max-depth"), 0, usize::MAX),
    FlagSpec::flag("help", None, Some("help")),
];

fn normalize_drive_upper_str(s: &str) -> String {
    let b = s.as_bytes();
    if b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':' {
        let mut out = String::with_capacity(s.len());
        out.push((b[0] as char).to_ascii_uppercase());
        out.push_str(&s[1..]);
        out
    } else {
        s.to_string()
    }
}

fn normalize_drive_upper_path(p: &Path) -> PathBuf {
    let s = p.to_string_lossy();
    let norm = normalize_drive_upper_str(&s);
    if norm == s.as_ref() {
        p.to_path_buf()
    } else {
        PathBuf::from(norm)
    }
}

pub(crate) fn run_du_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("du", DU_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "du",
                "[OPTIONS] [PATH...]",
                "Estimate file and directory space usage.",
                DU_SPECS,
            ),
            String::new(),
        );
    }
    let summarize = parsed.has("summarize");
    let human = parsed.has("human");
    let max_depth = parsed.last_usize("max_depth");
    let mut paths = parsed.into_positionals();
    if paths.is_empty() {
        paths.push(".".to_string());
    }

    let mut out = String::new();
    let mut err = String::new();
    let mut code = 0;
    for p in paths {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return (124, String::new(), String::new());
        }
        let root_raw = match ctx.resolve_path(cwd, &p, PathAccess::Read) {
            Ok(r) => r,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        let root = normalize_drive_upper_path(&root_raw);
        let p_disp = normalize_drive_upper_str(&p.replace('\\', "/"));
        let meta = match fs::metadata(&root) {
            Ok(m) => m,
            Err(e) => {
                err.push_str(&format!("du: {p}: {e}\n"));
                code = 1;
                continue;
            }
        };
        if !meta.is_dir() {
            let sz = meta.len();
            let disp = if human {
                crate::web::format_bytes(sz as usize)
            } else {
                format!("{}", sz.div_ceil(1024))
            };
            out.push_str(&format!("{disp}\t{p_disp}\n"));
            continue;
        }

        let mut totals: HashMap<PathBuf, u64> = HashMap::new();
        totals.insert(root.clone(), 0);
        for entry in WalkBuilder::new(&root).standard_filters(false).threads(4).build().flatten() {
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return (124, String::new(), String::new());
            }
            if ctx.root.is_some()
                && entry.path_is_symlink()
                && ctx
                    .resolve_path(cwd, &entry.path().to_string_lossy(), PathAccess::Read)
                    .is_err()
            {
                continue;
            }
            if entry.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                totals.entry(normalize_drive_upper_path(entry.path())).or_insert(0);
            } else if entry.file_type().map(|t| t.is_file()).unwrap_or(false) {
                let sz = entry.metadata().map(|m| m.len()).unwrap_or(0);
                let mut cur = entry.path().parent();
                while let Some(dir) = cur {
                    let dir_norm = normalize_drive_upper_path(dir);
                    *totals.entry(dir_norm.clone()).or_insert(0) += sz;
                    if dir_norm == root {
                        break;
                    }
                    cur = dir.parent();
                }
            }
        }
        if summarize {
            let tot = totals.get(&root).copied().unwrap_or(0);
            let disp = if human {
                crate::web::format_bytes(tot as usize)
            } else {
                format!("{}", tot.div_ceil(1024))
            };
            out.push_str(&format!("{disp}\t{p_disp}\n"));
        } else {
            let mut rows: Vec<(PathBuf, u64)> = totals.into_iter().collect();
            rows.sort_by(|a, b| a.0.cmp(&b.0));
            for (dir, sz) in rows {
                let depth = dir.strip_prefix(&root).map(|r| r.components().count()).unwrap_or(0);
                if max_depth.map(|m| depth <= m).unwrap_or(true) {
                    let disp = if human {
                        crate::web::format_bytes(sz as usize)
                    } else {
                        format!("{}", sz.div_ceil(1024))
                    };
                    let rel = normalize_drive_upper_str(&format_path_display(cwd, &dir));
                    let label = if rel.is_empty() { "." } else { &rel };
                    out.push_str(&format!("{disp}\t{label}\n"));
                }
            }
        }
    }
    (code, out, err)
}

pub struct PathUtilCommand {
    pub(crate) ctx: ExecCtx,
    pub kind: PathUtilKind,
}

#[derive(Clone, Copy)]
pub enum PathUtilKind {
    Basename,
    Dirname,
    Realpath,
}

fn exec_blocking_triple<F>(
    context: ShellCommandContext,
    f: F,
) -> LocalBoxFuture<'static, ExecuteResult>
where
    F: FnOnce() -> (i32, String, String) + Send + 'static,
{
    let mut stdout = context.stdout;
    let mut stderr = context.stderr;
    async move {
        let code = tokio::task::spawn_blocking(move || {
            let (c, out, err) = f();
            pipe_bytes(&mut stdout, &mut stderr, out.as_bytes(), err.as_bytes());
            c
        })
        .await
        .unwrap_or(1);
        ExecuteResult::from_exit_code(code)
    }
    .boxed_local()
}

impl ShellCommand for PathUtilCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let kind = self.kind;
        let ctx = self.ctx.clone();
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        exec_blocking_triple(context, move || run_path_util_sync(kind, &args, &cwd, &ctx))
    }
}

pub(crate) const PATH_UTIL_SPECS: &[FlagSpec] = &[FlagSpec::flag("help", Some('h'), Some("help"))];

pub(crate) fn run_path_util_sync(
    kind: PathUtilKind,
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
) -> (i32, String, String) {
    let cmd_name = match kind {
        PathUtilKind::Basename => "basename",
        PathUtilKind::Dirname => "dirname",
        PathUtilKind::Realpath => "realpath",
    };
    let parsed = match PosixArgParser::parse(cmd_name, PATH_UTIL_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        let (synopsis, desc) = match kind {
            PathUtilKind::Basename => ("NAME [SUFFIX]", "Strip directory and optional suffix from filenames."),
            PathUtilKind::Dirname => ("NAME", "Strip last component from file name."),
            PathUtilKind::Realpath => ("PATH", "Print the resolved canonical path."),
        };
        return (
            0,
            PosixArgParser::format_usage(cmd_name, synopsis, desc, PATH_UTIL_SPECS),
            String::new(),
        );
    }
    let positional = parsed.into_positionals();
    let Some(raw) = positional.first() else {
        return (1, String::new(), "missing path operand\n".to_string());
    };
    let norm = raw.replace('\\', "/");
    match kind {
        PathUtilKind::Basename => {
            let mut b = Path::new(&norm)
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or(norm);
            if let Some(suffix) = positional.get(1) {
                if b.len() > suffix.len() && b.ends_with(suffix.as_str()) {
                    b.truncate(b.len() - suffix.len());
                }
            }
            (0, format!("{b}\n"), String::new())
        }
        PathUtilKind::Dirname => {
            let trimmed = norm.trim_end_matches('/');
            let d = if norm.starts_with('/') && trimmed.is_empty() {
                "/".to_string()
            } else if norm.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic())
                && norm.as_bytes().get(1) == Some(&b':')
                && (norm.len() == 2 || norm[2..].bytes().all(|b| b == b'/'))
            {
                format!("{}/", &norm[..2])
            } else {
                Path::new(&norm)
                    .parent()
                    .map(|p| {
                        let s = p.to_string_lossy().into_owned();
                        if s.is_empty() { ".".to_string() } else { s }
                    })
                    .unwrap_or_else(|| ".".to_string())
            };
            (0, format!("{d}\n"), String::new())
        }
        PathUtilKind::Realpath => match ctx.resolve_path(cwd, raw, PathAccess::Read) {
            Ok(resolved) => {
                let canonical = crate::shell::canonicalize_clean(&resolved).unwrap_or(resolved);
                if let Some(ref r) = ctx.root {
                    if let Err(msg) = crate::shell::check_path_within_root_access(r, &canonical, PathAccess::Read) {
                        return (1, String::new(), format!("{msg}\n"));
                    }
                }
                (
                    0,
                    format!("{}\n", canonical.to_string_lossy().replace('\\', "/")),
                    String::new(),
                )
            }
            Err(msg) => (1, String::new(), format!("{msg}\n")),
        },
    }
}

pub struct TouchCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for TouchCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        exec_blocking_triple(context, move || run_touch_sync(&args, &cwd, &ctx))
    }
}

const TOUCH_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("no_create", Some('c'), Some("no-create")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_touch_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("touch", TOUCH_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "touch",
                "[OPTIONS] FILE...",
                "Update file or directory timestamps or create empty files.",
                TOUCH_SPECS,
            ),
            String::new(),
        );
    }
    let no_create = parsed.has("no_create");
    let files = parsed.into_positionals();
    if files.is_empty() {
        return (1, String::new(), "touch: missing file operand\n".to_string());
    }
    let mut code = 0;
    let mut err = String::new();
    for a in files {
        // Unix: `/dev/null` is a real file, so a metadata write on it goes through normal
        // containment (Unlink skips the null-device shortcut) instead of the I/O exception.
        let access = if !cfg!(windows) && crate::shell::fence::is_null_device(&a) {
            PathAccess::Unlink
        } else {
            PathAccess::Write
        };
        let clean = match ctx.resolve_path(cwd, &a, access) {
            Ok(c) => c,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        if clean.exists() {
            #[cfg(windows)]
            let open_res = {
                use std::os::windows::fs::OpenOptionsExt;
                use windows_sys::Win32::Storage::FileSystem::{
                    FILE_FLAG_BACKUP_SEMANTICS, FILE_SHARE_DELETE, FILE_SHARE_READ,
                    FILE_SHARE_WRITE, FILE_WRITE_ATTRIBUTES,
                };
                if clean.is_dir() {
                    OpenOptions::new()
                        .access_mode(FILE_WRITE_ATTRIBUTES)
                        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)
                        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
                        .open(&clean)
                } else {
                    OpenOptions::new().write(true).open(&clean)
                }
            };
            // A directory cannot be opened for write on unix; futimens needs only ownership.
            #[cfg(not(windows))]
            let open_res = if clean.is_dir() {
                std::fs::File::open(&clean)
            } else {
                OpenOptions::new().write(true).open(&clean)
            };

            match open_res {
                Ok(file) => {
                    if let Err(e) = file.set_modified(SystemTime::now()) {
                        err.push_str(&format!("touch: {a}: {e}\n"));
                        code = 1;
                    } else {
                        workspace_cache::global().invalidate_file_mutation(&clean, true);
                    }
                }
                Err(e) => {
                    err.push_str(&format!("touch: {a}: {e}\n"));
                    code = 1;
                }
            }
        } else if !no_create {
            if raw_implies_dir_target(&a) {
                err.push_str(&format!("touch: cannot touch '{a}': No such file or directory\n"));
                code = 1;
                continue;
            }
            if let Err(e) = validate_safe_write_path_components(&clean, false) {
                err.push_str(&format!("touch: {a}: {e}\n"));
                code = 1;
                continue;
            }
            match OpenOptions::new().create(true).write(true).truncate(false).open(&clean) {
                Ok(_) => workspace_cache::global().invalidate_file_mutation(&clean, true),
                Err(e) => {
                    err.push_str(&format!("touch: {a}: {e}\n"));
                    code = 1;
                }
            }
        }
    }
    (code, String::new(), err)
}

pub struct PrintfCommand {
    pub stats: Arc<ExecStats>,
}

impl ShellCommand for PrintfCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let (code, out, err) = run_printf_sync(&args);
        let stdout = context.stdout;
        let stderr = context.stderr;
        async move {
            write_pipes_async(stdout, stderr, out.into_bytes(), err.into_bytes()).await;
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const PRINTF_SPECS: &[FlagSpec] = &[FlagSpec::flag("help", Some('h'), Some("help"))];

pub(crate) fn run_printf_sync(args: &[String]) -> (i32, String, String) {
    if args.is_empty() {
        return (0, String::new(), String::new());
    }
    if args[0] == "--help" || (args.len() == 1 && args[0] == "-h") {
        return (
            0,
            PosixArgParser::format_usage(
                "printf",
                "FORMAT [ARGUMENT...]",
                "Format and print data.",
                PRINTF_SPECS,
            ),
            String::new(),
        );
    }
    let slice = if args[0] == "--" { &args[1..] } else { args };
    if slice.is_empty() {
        return (0, String::new(), String::new());
    }
    let formatted = format_printf(&slice[0], &slice[1..]);
    (0, formatted, String::new())
}

pub fn format_printf(fmt: &str, args: &[String]) -> String {
    format_printf_inner(fmt, args, true, true)
}

fn parse_printf_i64(val: &str) -> i64 {
    let t = val.trim();
    if let Some(rest) = t.strip_prefix('\'').or_else(|| t.strip_prefix('"')) {
        return rest.chars().next().map(|c| c as i64).unwrap_or(0);
    }
    if let Ok(n) = t.parse::<i64>() {
        return n;
    }
    if let Ok(u) = t.parse::<u64>() {
        return u as i64;
    }
    let (neg, body) = if let Some(r) = t.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = t.strip_prefix('+') {
        (false, r)
    } else {
        (false, t)
    };
    if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        if let Ok(u) = u64::from_str_radix(hex, 16) {
            return if neg { (u as i64).wrapping_neg() } else { u as i64 };
        }
    }
    t.parse::<f64>().unwrap_or(0.0) as i64
}

fn parse_printf_u64(val: &str) -> u64 {
    let t = val.trim();
    if let Some(rest) = t.strip_prefix('\'').or_else(|| t.strip_prefix('"')) {
        return rest.chars().next().map(|c| c as u64).unwrap_or(0);
    }
    if let Ok(u) = t.parse::<u64>() {
        return u;
    }
    if let Ok(n) = t.parse::<i64>() {
        return n as u64;
    }
    let (neg, body) = if let Some(r) = t.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = t.strip_prefix('+') {
        (false, r)
    } else {
        (false, t)
    };
    if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        if let Ok(u) = u64::from_str_radix(hex, 16) {
            return if neg { u.wrapping_neg() } else { u };
        }
    }
    t.parse::<f64>().unwrap_or(0.0).max(0.0) as u64
}

fn apply_int_precision(digits: String, prec: Option<usize>) -> String {
    let Some(p) = prec else {
        return digits;
    };
    if p == 0 && digits == "0" {
        return String::new();
    }
    let p = p.min(MAX_FMT_WIDTH);
    if digits.len() < p {
        format!("{}{digits}", "0".repeat(p - digits.len()))
    } else {
        digits
    }
}

fn decode_printf_hex(
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    max_digits: usize,
) -> Option<u32> {
    let mut val = 0u32;
    let mut count = 0usize;
    while count < max_digits {
        let Some(&hc) = chars.peek() else { break };
        let Some(d) = hc.to_digit(16) else { break };
        chars.next();
        val = val.saturating_mul(16).saturating_add(d);
        count += 1;
    }
    (count > 0).then_some(val)
}

fn decode_octal_byte(
    first: char,
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    is_b_spec: bool,
) -> u32 {
    let extra = if is_b_spec && first == '0' { 3 } else { 2 };
    let mut val = (first as u8 - b'0') as u32;
    for _ in 0..extra {
        if let Some(&nd @ '0'..='7') = chars.peek() {
            chars.next();
            val = val * 8 + (nd as u8 - b'0') as u32;
        } else {
            break;
        }
    }
    val & 0xFF
}

/// Pushes the byte written by a `\xHH` / `\ddd` escape. A run of such escapes that spells
/// one valid UTF-8 sequence (e.g. `\xc3\xa9` or `\303\251`) becomes that character, matching
/// POSIX/bash `printf` and `awk`; anything else keeps the one-char-per-byte fallback.
fn push_byte_escape_run(
    out: &mut String,
    first: u32,
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    is_b_spec: bool,
) {
    let seq_len = match first {
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => 1,
    };
    if seq_len > 1 {
        let mut ahead = chars.clone();
        let mut buf = [first as u8, 0, 0, 0];
        let mut len = 1;
        while len < seq_len && ahead.next() == Some('\\') {
            let byte = match ahead.next() {
                Some('x') => decode_printf_hex(&mut ahead, 2),
                Some(d @ '0'..='7') => Some(decode_octal_byte(d, &mut ahead, is_b_spec)),
                _ => None,
            };
            match byte {
                Some(b @ 0x80..=0xBF) => {
                    buf[len] = b as u8;
                    len += 1;
                }
                _ => break,
            }
        }
        if len == seq_len {
            if let Ok(s) = std::str::from_utf8(&buf[..len]) {
                out.push_str(s);
                *chars = ahead;
                return;
            }
        }
    }
    if let Some(c) = char::from_u32(first) {
        out.push(c);
    }
}

fn push_printf_escape(
    out: &mut String,
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    is_b_spec: bool,
) -> bool {
    match chars.next() {
        Some('n') => out.push('\n'),
        Some('t') => out.push('\t'),
        Some('r') => out.push('\r'),
        Some('\\') => out.push('\\'),
        Some('"') => out.push('"'),
        Some('\'') => out.push('\''),
        Some('a') => out.push('\x07'),
        Some('b') => out.push('\x08'),
        Some('e') | Some('E') => out.push('\x1b'),
        Some('f') => out.push('\x0c'),
        Some('v') => out.push('\x0b'),
        Some('c') if is_b_spec => return true,
        Some('x') => {
            if let Some(v) = decode_printf_hex(chars, 2) {
                push_byte_escape_run(out, v, chars, is_b_spec);
            } else {
                out.push_str("\\x");
            }
        }
        Some('u') => {
            if let Some(v) = decode_printf_hex(chars, 4) {
                if let Some(c) = char::from_u32(v) {
                    out.push(c);
                }
            } else {
                out.push_str("\\u");
            }
        }
        Some('U') => {
            if let Some(v) = decode_printf_hex(chars, 8) {
                if let Some(c) = char::from_u32(v) {
                    out.push(c);
                }
            } else {
                out.push_str("\\U");
            }
        }
        Some(d @ '0'..='7') => {
            let val = decode_octal_byte(d, chars, is_b_spec);
            push_byte_escape_run(out, val, chars, is_b_spec);
        }
        Some(o) => {
            if is_b_spec {
                out.push('\\');
            }
            out.push(o);
        }
        None => out.push('\\'),
    }
    false
}

fn unescape_printf_b_arg(arg: &str) -> (String, bool) {
    let mut out = String::with_capacity(arg.len());
    let mut chars = arg.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if push_printf_escape(&mut out, &mut chars, true) {
                return (out, true);
            }
        } else {
            out.push(ch);
        }
    }
    (out, false)
}

fn format_printf_arg_padded(rendered: String, left_align: bool, zero_pad: bool, width: usize) -> String {
    let width = width.min(MAX_FMT_WIDTH);
    let char_len = rendered.chars().count();
    if width <= char_len {
        return rendered;
    }
    let pad = width - char_len;
    if left_align {
        format!("{rendered}{}", " ".repeat(pad))
    } else if zero_pad {
        if let Some(sign) = rendered.chars().next().filter(|c| matches!(c, '-' | '+' | ' ')) {
            format!("{sign}{}{}", "0".repeat(pad), &rendered[sign.len_utf8()..])
        } else if let Some(prefix) = rendered.get(..2).filter(|p| *p == "0x" || *p == "0X") {
            format!("{prefix}{}{}", "0".repeat(pad), &rendered[2..])
        } else {
            format!("{}{rendered}", "0".repeat(pad))
        }
    } else {
        format!("{}{rendered}", " ".repeat(pad))
    }
}

fn format_printf_inner(fmt: &str, args: &[String], unescape_fmt: bool, repeat_fmt: bool) -> String {
    let mut out = String::new();
    let mut arg_idx = 0usize;
    loop {
        let start_arg_idx = arg_idx;
        let mut chars = fmt.chars().peekable();
        while let Some(ch) = chars.next() {
            if unescape_fmt && ch == '\\' {
                let _ = push_printf_escape(&mut out, &mut chars, false);
            } else if ch == '%' {
                if chars.peek() == Some(&'%') {
                    chars.next();
                    out.push('%');
                    continue;
                }
                let mut left_align = false;
                let mut zero_pad = false;
                let mut plus_sign = false;
                let mut space_sign = false;
                let mut alt_form = false;
                while let Some(&f) = chars.peek() {
                    match f {
                        '-' => left_align = true,
                        '0' => zero_pad = true,
                        '+' => plus_sign = true,
                        ' ' => space_sign = true,
                        '#' => alt_form = true,
                        _ => break,
                    }
                    chars.next();
                }
                if left_align {
                    zero_pad = false;
                }
                let width: usize = if chars.peek() == Some(&'*') {
                    chars.next();
                    let w_arg = args.get(arg_idx).map(String::as_str).unwrap_or("0");
                    arg_idx += 1;
                    let w_val = parse_printf_i64(w_arg);
                    if w_val < 0 {
                        left_align = true;
                        zero_pad = false;
                        w_val.unsigned_abs().min(MAX_FMT_WIDTH as u64) as usize
                    } else {
                        (w_val as u64).min(MAX_FMT_WIDTH as u64) as usize
                    }
                } else {
                    let mut width_str = String::new();
                    while let Some(&c) = chars.peek() {
                        if c.is_ascii_digit() {
                            width_str.push(c);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    if width_str.is_empty() {
                        0
                    } else {
                        width_str.parse::<usize>().unwrap_or(MAX_FMT_WIDTH).min(MAX_FMT_WIDTH)
                    }
                };
                let mut prec: Option<usize> = None;
                if chars.peek() == Some(&'.') {
                    chars.next();
                    if chars.peek() == Some(&'*') {
                        chars.next();
                        let p_arg = args.get(arg_idx).map(String::as_str).unwrap_or("0");
                        arg_idx += 1;
                        let p_val = parse_printf_i64(p_arg);
                        if p_val >= 0 {
                            prec = Some((p_val as u64).min(MAX_FMT_WIDTH as u64) as usize);
                        }
                    } else {
                        let mut prec_str = String::new();
                        while let Some(&c) = chars.peek() {
                            if c.is_ascii_digit() {
                                prec_str.push(c);
                                chars.next();
                            } else {
                                break;
                            }
                        }
                        let parsed_prec = if prec_str.is_empty() {
                            0
                        } else {
                            prec_str.parse::<usize>().unwrap_or(MAX_FMT_WIDTH).min(MAX_FMT_WIDTH)
                        };
                        prec = Some(parsed_prec);
                    }
                }
                // Optional length modifiers like l/ll/h
                while let Some(&c) = chars.peek() {
                    if matches!(c, 'l' | 'h' | 'z') {
                        chars.next();
                    } else {
                        break;
                    }
                }
                let kind = chars.next().unwrap_or('s');
                let val = args.get(arg_idx).map(String::as_str).unwrap_or("");
                arg_idx += 1;
                let int_zero_pad = zero_pad && prec.is_none();
                match kind {
                    'd' | 'i' => {
                        let n = parse_printf_i64(val);
                        let digits = apply_int_precision(n.unsigned_abs().to_string(), prec);
                        let s = if n < 0 {
                            format!("-{digits}")
                        } else if plus_sign {
                            format!("+{digits}")
                        } else if space_sign {
                            format!(" {digits}")
                        } else {
                            digits
                        };
                        out.push_str(&format_printf_arg_padded(s, left_align, int_zero_pad, width));
                    }
                    'u' => {
                        let n = parse_printf_u64(val);
                        let digits = apply_int_precision(n.to_string(), prec);
                        out.push_str(&format_printf_arg_padded(digits, left_align, int_zero_pad, width));
                    }
                    'x' => {
                        let n = parse_printf_u64(val);
                        let digits = apply_int_precision(format!("{n:x}"), prec);
                        let raw = if alt_form && n != 0 {
                            format!("0x{digits}")
                        } else {
                            digits
                        };
                        out.push_str(&format_printf_arg_padded(raw, left_align, int_zero_pad, width));
                    }
                    'X' => {
                        let n = parse_printf_u64(val);
                        let digits = apply_int_precision(format!("{n:X}"), prec);
                        let raw = if alt_form && n != 0 {
                            format!("0X{digits}")
                        } else {
                            digits
                        };
                        out.push_str(&format_printf_arg_padded(raw, left_align, int_zero_pad, width));
                    }
                    'o' => {
                        let n = parse_printf_u64(val);
                        let digits = apply_int_precision(format!("{n:o}"), prec);
                        let raw = if alt_form && n != 0 && !digits.starts_with('0') {
                            format!("0{digits}")
                        } else {
                            digits
                        };
                        out.push_str(&format_printf_arg_padded(raw, left_align, int_zero_pad, width));
                    }
                    'f' | 'F' => {
                        let n = val.trim().parse::<f64>().unwrap_or(0.0);
                        let p = prec.unwrap_or(6);
                        let raw = format!("{n:.p$}");
                        let s = if !raw.starts_with('-') && plus_sign {
                            format!("+{raw}")
                        } else if !raw.starts_with('-') && space_sign {
                            format!(" {raw}")
                        } else {
                            raw
                        };
                        out.push_str(&format_printf_arg_padded(s, left_align, zero_pad, width));
                    }
                    'c' => {
                        let c_str = val.chars().next().map(|c| c.to_string()).unwrap_or_default();
                        out.push_str(&format_printf_arg_padded(c_str, left_align, false, width));
                    }
                    'b' => {
                        let (decoded, stop) = unescape_printf_b_arg(val);
                        let s = if let Some(p) = prec {
                            decoded.chars().take(p).collect::<String>()
                        } else {
                            decoded
                        };
                        out.push_str(&format_printf_arg_padded(s, left_align, false, width));
                        if stop {
                            return out;
                        }
                    }
                    _ => {
                        let s = if let Some(p) = prec {
                            val.chars().take(p).collect::<String>()
                        } else {
                            val.to_string()
                        };
                        out.push_str(&format_printf_arg_padded(s, left_align, false, width));
                    }
                }
            } else {
                out.push(ch);
            }
        }
        if !repeat_fmt || arg_idx >= args.len() || arg_idx == start_arg_idx {
            break;
        }
    }
    out
}

pub struct WhichCommand {
    pub stats: Arc<ExecStats>,
}

impl ShellCommand for WhichCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let env = context.state.env_vars().clone();
        exec_blocking_triple(context, move || run_which_sync(&args, &cwd, &env))
    }
}

const WHICH_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("all", Some('a'), Some("all")),
    FlagSpec::flag("silent", Some('s'), Some("silent")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_which_sync(
    args: &[String],
    cwd: &Path,
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
) -> (i32, String, String) {
    let parsed = match PosixArgParser::parse("which", WHICH_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => return (1, String::new(), format!("{e}\n")),
    };
    if parsed.has("help") {
        return (
            0,
            PosixArgParser::format_usage(
                "which",
                "[OPTIONS] COMMAND...",
                "Locate a command as a built-in or on PATH.",
                WHICH_SPECS,
            ),
            String::new(),
        );
    }
    let all = parsed.has("all");
    let silent = parsed.has("silent");
    let names = parsed.into_positionals();
    let mut code = 0;
    let mut out = String::new();
    let mut err = String::new();
    for name in &names {
        let is_builtin = crate::shell::is_builtin_name(name);
        if all {
            let mut found = false;
            if is_builtin {
                found = true;
                if !silent {
                    out.push_str(&format!("{name}: fastsh built-in\n"));
                }
            }
            for p in runner::resolve_all_executables(std::ffi::OsStr::new(name), cwd, env) {
                found = true;
                if !silent {
                    out.push_str(&format!("{}\n", p.to_string_lossy().replace('\\', "/")));
                }
            }
            if !found {
                if !silent {
                    err.push_str(&format!("{name} not found\n"));
                }
                code = 1;
            }
        } else if is_builtin {
            if !silent {
                out.push_str(&format!("{name}: fastsh built-in\n"));
            }
        } else if let Ok(p) = runner::resolve_executable(std::ffi::OsStr::new(name), cwd, env) {
            if !silent {
                out.push_str(&format!("{}\n", p.to_string_lossy().replace('\\', "/")));
            }
        } else {
            if !silent {
                err.push_str(&format!("{name} not found\n"));
            }
            code = 1;
        }
    }
    (code, out, err)
}

pub struct EnvCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for EnvCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env_orig = context.state.env_vars().clone();
            let stdin_opt = if stdin_is_connected(&context.stdin) {
                Some(context.stdin)
            } else {
                None
            };
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_env_sync(&args, &cwd, &env_orig, &ctx, stdin_opt, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const ENV_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("ignore_env", Some('i'), Some("ignore-environment")),
    FlagSpec::str("unset", Some('u'), Some("unset")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_env_sync(
    args: &[String],
    cwd: &Path,
    env_orig: &HashMap<std::ffi::OsString, std::ffi::OsString>,
    ctx: &ExecCtx,
    stdin: Option<ShellPipeReader>,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse(
        "env",
        ENV_SPECS,
        args,
        ParseOptions {
            stop_at_first_positional: true,
            ..Default::default()
        },
    ) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 125;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "env",
            "[OPTIONS] [NAME=VALUE...] [COMMAND [ARG...]]",
            "Run a program in a modified environment or print environment variables.",
            ENV_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let clear_env = parsed.has("ignore_env");
    let unsets: Vec<String> = parsed.strs("unset").into_iter().map(str::to_string).collect();
    let pos = parsed.into_positionals();
    let mut assigns: Vec<(String, String)> = Vec::new();
    let mut cmd_idx = pos.len();
    for (idx, a) in pos.iter().enumerate() {
        if let Some((k, v)) = a.split_once('=') {
            assigns.push((k.to_string(), v.to_string()));
        } else {
            cmd_idx = idx;
            break;
        }
    }

    let mut env_map: HashMap<std::ffi::OsString, std::ffi::OsString> = if clear_env {
        HashMap::new()
    } else {
        env_orig.clone()
    };
    for u in unsets {
        let stale: Vec<_> = env_map
            .keys()
            .filter(|k| crate::shell::env_key_eq(&k.to_string_lossy(), &u))
            .cloned()
            .collect();
        for k in stale {
            env_map.remove(&k);
        }
    }
    for (k, v) in assigns {
        let stale: Vec<_> = env_map
            .keys()
            .filter(|ek| crate::shell::env_key_eq(&ek.to_string_lossy(), &k))
            .cloned()
            .collect();
        for sk in stale {
            env_map.remove(&sk);
        }
        env_map.insert(std::ffi::OsString::from(k), std::ffi::OsString::from(v));
    }

    if cmd_idx < pos.len() {
        let cmd_name = &pos[cmd_idx];
        let cmd_args = &pos[cmd_idx + 1..];
        let (code, o, e, used_ext) =
            dispatch_subcommand(cmd_name, cmd_args, cwd, &env_map, ctx, stdin);
        if used_ext {
            ctx.stats.used_external.store(true, Ordering::Relaxed);
        }
        pipe_bytes(stdout, stderr, o.as_bytes(), e.as_bytes());
        code
    } else {
        let mut pairs: Vec<(String, String)> = env_map
            .iter()
            .map(|(k, v)| (k.to_string_lossy().into_owned(), v.to_string_lossy().into_owned()))
            .collect();
        pairs.sort_by(|a, b| a.0.cmp(&b.0));
        let mut out = String::new();
        for (k, v) in pairs {
            out.push_str(&format!("{k}={v}\n"));
        }
        pipe_bytes(stdout, stderr, out.as_bytes(), b"");
        0
    }
}

// ============================================================================
// Zero-spawn POSIX helpers: `date`, `hostname`, `whoami`, `printenv`, `time`
// ============================================================================

#[derive(Clone, Copy)]
pub enum SysUtilKind {
    Date,
    Hostname,
    Whoami,
}

pub struct SysUtilCommand {
    pub(crate) ctx: ExecCtx,
    pub kind: SysUtilKind,
}

impl ShellCommand for SysUtilCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let kind = self.kind;
        let args = arg_strings(&context.args);
        let env_map = context.state.env_vars().clone();
        exec_blocking_triple(context, move || match kind {
            SysUtilKind::Date => run_date_sync(&args),
            SysUtilKind::Hostname => run_hostname_sync(&args, &env_map),
            SysUtilKind::Whoami => run_whoami_sync(&args, &env_map),
        })
    }
}

/// Days since 1970-01-01 for a proleptic Gregorian civil date.
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let mp = if m > 2 { m - 3 } else { m + 9 };
    let doy = (153 * mp + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// Local UTC offset (seconds east of UTC) in effect at UTC epoch `secs`, via
/// the active Windows time zone (DST-aware for that instant).
#[cfg(windows)]
fn local_utc_offset_secs(secs: i64) -> Option<i32> {
    use windows_sys::Win32::Foundation::SYSTEMTIME;
    use windows_sys::Win32::System::Time::SystemTimeToTzSpecificLocalTime;
    let (y, m, d, hour, min, sec) = utc_ymdhms_from_secs(secs);
    if !(1601..=30827).contains(&y) {
        return None;
    }
    let utc = SYSTEMTIME {
        wYear: y as u16,
        wMonth: m as u16,
        wDayOfWeek: 0,
        wDay: d as u16,
        wHour: hour as u16,
        wMinute: min as u16,
        wSecond: sec as u16,
        wMilliseconds: 0,
    };
    // SAFETY: both pointers reference valid stack `SYSTEMTIME`s for the whole
    // call; a null zone pointer selects the currently active time zone.
    let mut local: SYSTEMTIME = unsafe { std::mem::zeroed() };
    let ok = unsafe { SystemTimeToTzSpecificLocalTime(std::ptr::null(), &utc, &mut local) } != 0;
    if !ok {
        return None;
    }
    let local_secs = days_from_civil(local.wYear as i64, local.wMonth as i64, local.wDay as i64)
        * 86_400
        + local.wHour as i64 * 3600
        + local.wMinute as i64 * 60
        + local.wSecond as i64;
    let off = local_secs - secs;
    // Real zones span UTC-12..UTC+14; anything else is a broken conversion.
    (off.abs() <= 18 * 3600).then_some(off as i32)
}

#[cfg(unix)]
fn local_utc_offset_secs(secs: i64) -> Option<i32> {
    let t = secs as libc::time_t;
    // SAFETY: zeroed `tm` is a valid out-parameter; `localtime_r` is the thread-safe variant.
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    if unsafe { libc::localtime_r(&t, &mut tm) }.is_null() {
        return None;
    }
    let off = tm.tm_gmtoff;
    // Real zones span UTC-12..UTC+14; anything else is a broken conversion.
    (off.abs() <= 18 * 3600).then_some(off as i32)
}

#[cfg(not(any(windows, unix)))]
fn local_utc_offset_secs(_secs: i64) -> Option<i32> {
    None
}

/// `UTC` for a zero offset, else `UTC+05:30` / `UTC-08:00`: whitespace-free
/// (unlike Windows zone display names) so `awk` field splitting stays stable.
fn utc_offset_label(offset_secs: i32) -> String {
    if offset_secs == 0 {
        return "UTC".to_string();
    }
    let sign = if offset_secs < 0 { '-' } else { '+' };
    let abs = offset_secs.unsigned_abs();
    format!("UTC{sign}{:02}:{:02}", abs / 3600, (abs % 3600) / 60)
}

/// Decomposes UTC epoch `secs` into local
/// `(year, month, day, hour, minute, second, utc_offset_secs, zone_label)`.
/// Shared by `date` and `ls -l`; falls back to UTC when the zone lookup fails.
pub(crate) fn local_ymdhms_from_secs(secs: i64) -> (i32, u32, u32, u32, u32, u32, i32, String) {
    let offset = local_utc_offset_secs(secs).unwrap_or(0);
    let (y, m, d, hour, min, sec) = utc_ymdhms_from_secs(secs + offset as i64);
    (
        y as i32,
        m as u32,
        d as u32,
        hour as u32,
        min as u32,
        sec as u32,
        offset,
        utc_offset_label(offset),
    )
}

const DATE_WEEKDAYS: [&str; 7] = [
    "Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday",
];
const DATE_MONTHS: [&str; 12] = [
    "January", "February", "March", "April", "May", "June", "July", "August", "September",
    "October", "November", "December",
];

/// GNU `date` default output layout.
const DATE_DEFAULT_FMT: &str = "%a %b %e %H:%M:%S %Z %Y";

/// Formats `secs` with a `strftime` subset. Unknown `%X` specifiers are an
/// error (GNU would print something; echoing `%X` back silently lies).
fn format_date_pattern(fmt: &str, secs: i64, utc: bool) -> Result<String, String> {
    let (y, m, d, hour, min, sec, offset, zone) = if utc {
        let (y, m, d, h, mi, s) = utc_ymdhms_from_secs(secs);
        (y as i32, m as u32, d as u32, h as u32, mi as u32, s as u32, 0, "UTC".to_string())
    } else {
        local_ymdhms_from_secs(secs)
    };
    let days = days_from_civil(y as i64, m as i64, d as i64);
    let wday = (days + 4).rem_euclid(7) as usize; // 1970-01-01 was a Thursday
    let yday = days - days_from_civil(y as i64, 1, 1) + 1;
    let weekday = DATE_WEEKDAYS[wday];
    let month = DATE_MONTHS[(m as usize).clamp(1, 12) - 1];
    let off_sign = if offset < 0 { '-' } else { '+' };
    let off_abs = offset.unsigned_abs();
    let (off_h, off_m) = (off_abs / 3600, (off_abs % 3600) / 60);
    let hour12 = if hour % 12 == 0 { 12 } else { hour % 12 };

    let mut out = String::with_capacity(fmt.len() + 16);
    let mut chars = fmt.chars();
    while let Some(ch) = chars.next() {
        if ch != '%' {
            out.push(ch);
            continue;
        }
        match chars.next() {
            Some('%') => out.push('%'),
            Some('Y') => out.push_str(&format!("{y:04}")),
            Some('y') => out.push_str(&format!("{:02}", y.rem_euclid(100))),
            Some('C') => out.push_str(&format!("{:02}", y.div_euclid(100))),
            Some('m') => out.push_str(&format!("{m:02}")),
            Some('d') => out.push_str(&format!("{d:02}")),
            Some('e') => out.push_str(&format!("{d:>2}")),
            Some('j') => out.push_str(&format!("{yday:03}")),
            Some('H') => out.push_str(&format!("{hour:02}")),
            Some('I') => out.push_str(&format!("{hour12:02}")),
            Some('M') => out.push_str(&format!("{min:02}")),
            Some('S') => out.push_str(&format!("{sec:02}")),
            Some('p') => out.push_str(if hour < 12 { "AM" } else { "PM" }),
            Some('s') => out.push_str(&secs.to_string()),
            Some('F') => out.push_str(&format!("{y:04}-{m:02}-{d:02}")),
            Some('D') => out.push_str(&format!("{m:02}/{d:02}/{:02}", y.rem_euclid(100))),
            Some('T') => out.push_str(&format!("{hour:02}:{min:02}:{sec:02}")),
            Some('R') => out.push_str(&format!("{hour:02}:{min:02}")),
            Some('a') => out.push_str(&weekday[..3]),
            Some('A') => out.push_str(weekday),
            Some('b') | Some('h') => out.push_str(&month[..3]),
            Some('B') => out.push_str(month),
            Some('u') => out.push_str(&(if wday == 0 { 7 } else { wday }).to_string()),
            Some('w') => out.push_str(&wday.to_string()),
            Some('Z') => out.push_str(&zone),
            Some('z') => out.push_str(&format!("{off_sign}{off_h:02}{off_m:02}")),
            Some(':') if chars.clone().next() == Some('z') => {
                chars.next();
                out.push_str(&format!("{off_sign}{off_h:02}:{off_m:02}"));
            }
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some(other) => {
                return Err(format!("date: unsupported format specifier '%{other}'"));
            }
            None => out.push('%'),
        }
    }
    Ok(out)
}

pub(crate) fn run_date_sync(args: &[String]) -> (i32, String, String) {
    #[derive(Clone, Copy)]
    enum DateFmt {
        Default,
        IsoDate,
        IsoMinutes,
        IsoSeconds,
    }
    fn iso_mode(spec: &str) -> Option<DateFmt> {
        match spec {
            "" | "date" => Some(DateFmt::IsoDate),
            "minutes" => Some(DateFmt::IsoMinutes),
            "seconds" => Some(DateFmt::IsoSeconds),
            _ => None,
        }
    }
    let mut mode = DateFmt::Default;
    let mut utc = false;
    let mut custom_fmt: Option<String> = None;
    for a in args {
        if a == "-h" || a == "--help" {
            return (
                0,
                "usage: date [-u|--utc] [-I[date|minutes|seconds]|--iso-8601[=SPEC]] [+FORMAT]\n"
                    .to_string(),
                String::new(),
            );
        } else if a == "-u" || a == "--utc" || a == "--universal" {
            utc = true;
        } else if let Some(spec) = a
            .strip_prefix("--iso-8601")
            .and_then(|r| if r.is_empty() { Some("") } else { r.strip_prefix('=') })
        {
            match iso_mode(spec) {
                Some(m) => mode = m,
                None => {
                    return (1, String::new(), format!("date: unsupported ISO-8601 precision '{spec}'\n"))
                }
            }
            custom_fmt = None;
        } else if let Some(f) = a.strip_prefix('+') {
            custom_fmt = Some(f.to_string());
        } else if a.starts_with('-') && a.len() > 1 && !a.starts_with("--") {
            let flags = &a[1..];
            if let Some(pos) = flags.find('I') {
                // `-I` consumes the rest of the cluster as its precision (`-Iseconds`, `-uI`).
                if !flags[..pos].chars().all(|c| c == 'u') {
                    let bad = flags[..pos].chars().find(|&c| c != 'u').unwrap_or('?');
                    return (1, String::new(), format!("date: unsupported flag '-{bad}'\n"));
                }
                if pos > 0 {
                    utc = true;
                }
                let spec = &flags[pos + 1..];
                match iso_mode(spec) {
                    Some(m) => mode = m,
                    None => {
                        return (1, String::new(), format!("date: unsupported ISO-8601 precision '{spec}'\n"))
                    }
                }
                custom_fmt = None;
            } else {
                for ch in flags.chars() {
                    match ch {
                        'u' => utc = true,
                        _ => return (1, String::new(), format!("date: unsupported flag '-{ch}'\n")),
                    }
                }
            }
        } else if a.starts_with('-') {
            return (1, String::new(), format!("date: unsupported flag '{a}'\n"));
        } else {
            return (1, String::new(), format!("date: unsupported operand '{a}'\n"));
        }
    }
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs() as i64;
    // `-u` ISO output keeps the historical `Z` suffix; local time uses `+HH:MM`.
    let iso_zone = if utc { "Z" } else { "%:z" };
    let fmt: Cow<'_, str> = match (&custom_fmt, mode) {
        (Some(f), _) => Cow::Borrowed(f.as_str()),
        (None, DateFmt::Default) => Cow::Borrowed(DATE_DEFAULT_FMT),
        (None, DateFmt::IsoDate) => Cow::Borrowed("%F"),
        (None, DateFmt::IsoMinutes) => Cow::Owned(format!("%FT%H:%M{iso_zone}")),
        (None, DateFmt::IsoSeconds) => Cow::Owned(format!("%FT%T{iso_zone}")),
    };
    match format_date_pattern(&fmt, secs, utc) {
        Ok(body) => (0, format!("{body}\n"), String::new()),
        Err(msg) => (1, String::new(), format!("{msg}\n")),
    }
}

fn env_or_proc(env: &HashMap<std::ffi::OsString, std::ffi::OsString>, key: &str) -> String {
    lookup_env_ci(env, key)
        .map(|v| v.to_string_lossy().into_owned())
        .filter(|s| !s.is_empty())
        .or_else(|| std::env::var(key).ok().filter(|s| !s.is_empty()))
        .unwrap_or_default()
}

/// `gethostname(3)`, empty on failure.
#[cfg(unix)]
fn unix_host_name() -> String {
    let mut buf = [0u8; 256];
    // SAFETY: the buffer is valid for its full length; the result is NUL-terminated on success.
    if unsafe { libc::gethostname(buf.as_mut_ptr().cast(), buf.len()) } != 0 {
        return String::new();
    }
    let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[..end]).into_owned()
}

/// Account name of the effective user (`getpwuid_r`), empty when it has no entry.
#[cfg(unix)]
fn unix_user_name() -> String {
    let mut pw: libc::passwd = unsafe { std::mem::zeroed() };
    let mut result: *mut libc::passwd = std::ptr::null_mut();
    let mut buf = vec![0 as libc::c_char; 4096];
    // SAFETY: all pointers are valid for the call; `pw_name` points into `buf` on success.
    let rc = unsafe { libc::getpwuid_r(libc::geteuid(), &mut pw, buf.as_mut_ptr(), buf.len(), &mut result) };
    if rc != 0 || result.is_null() || pw.pw_name.is_null() {
        return String::new();
    }
    unsafe { std::ffi::CStr::from_ptr(pw.pw_name) }.to_string_lossy().into_owned()
}

pub(crate) fn run_hostname_sync(
    args: &[String],
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
) -> (i32, String, String) {
    for a in args {
        match a.as_str() {
            "-h" | "--help" => {
                return (
                    0,
                    "usage: hostname [-s|--short|-f|--fqdn]\n".to_string(),
                    String::new(),
                );
            }
            "-s" | "--short" | "-f" | "--fqdn" | "-F" => {}
            s if s.starts_with('-') => {
                return (1, String::new(), format!("hostname: unsupported flag '{s}'\n"));
            }
            other => {
                return (
                    1,
                    String::new(),
                    format!("hostname: unsupported operand '{other}'\n"),
                );
            }
        }
    }
    let name = env_or_proc(env, "COMPUTERNAME");
    #[cfg(unix)]
    let name = if name.is_empty() { unix_host_name() } else { name };
    let out = if name.is_empty() {
        "unknown".to_string()
    } else {
        name
    };
    (0, format!("{out}\n"), String::new())
}

pub(crate) fn run_whoami_sync(
    args: &[String],
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
) -> (i32, String, String) {
    if let Some(a) = args.first() {
        match a.as_str() {
            "-h" | "--help" => {
                return (0, "usage: whoami\n".to_string(), String::new());
            }
            s if s.starts_with('-') => {
                return (1, String::new(), format!("whoami: unsupported flag '{s}'\n"));
            }
            other => {
                return (
                    1,
                    String::new(),
                    format!("whoami: unsupported operand '{other}'\n"),
                );
            }
        }
    }
    let user = env_or_proc(env, "USERNAME");
    #[cfg(unix)]
    let user = if user.is_empty() { unix_user_name() } else { user };
    let domain = env_or_proc(env, "USERDOMAIN");
    let out = if user.is_empty() {
        "unknown\n".to_string()
    } else if domain.is_empty() {
        format!("{user}\n")
    } else {
        format!("{domain}\\{user}\n")
    };
    (0, out, String::new())
}

pub struct PrintenvCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for PrintenvCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let env_map = context.state.env_vars().clone();
        let mut stdout = context.stdout;
        let mut stderr = context.stderr;
        async move {
            let code = tokio::task::spawn_blocking(move || {
                run_printenv_sync(&args, &env_map, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const PRINTENV_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("null", Some('0'), Some("null")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_printenv_sync(
    args: &[String],
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("printenv", PRINTENV_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            pipe_bytes(stdout, stderr, b"", format!("{e}\n").as_bytes());
            return 2;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "printenv",
            "[OPTION]... [VARIABLE]...",
            "Print the values of the specified environment VARIABLE(s), or all variables.",
            PRINTENV_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let sep = if parsed.has("null") { '\0' } else { '\n' };
    let names = parsed.into_positionals();
    if names.is_empty() {
        let mut pairs: Vec<(String, String)> = env
            .iter()
            .map(|(k, v)| (k.to_string_lossy().into_owned(), v.to_string_lossy().into_owned()))
            .collect();
        pairs.sort_by(|a, b| a.0.cmp(&b.0));
        let mut out = String::new();
        for (k, v) in pairs {
            out.push_str(&format!("{k}={v}{sep}"));
        }
        pipe_bytes(stdout, stderr, out.as_bytes(), b"");
        0
    } else {
        let mut code = 0;
        let mut out = String::new();
        for name in &names {
            match lookup_env_ci(env, name) {
                Some(v) => out.push_str(&format!("{}{sep}", v.to_string_lossy())),
                None => code = 1,
            }
        }
        pipe_bytes(stdout, stderr, out.as_bytes(), b"");
        code
    }
}

pub struct TimeCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for TimeCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env_map = context.state.env_vars().clone();
            let stdin_opt = if stdin_is_connected(&context.stdin) {
                Some(context.stdin)
            } else {
                None
            };
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_time_sync(&args, &cwd, &env_map, &ctx, stdin_opt, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const TIME_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("posix", Some('p'), Some("portability")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_time_sync(
    args: &[String],
    cwd: &Path,
    env: &HashMap<std::ffi::OsString, std::ffi::OsString>,
    ctx: &ExecCtx,
    stdin: Option<ShellPipeReader>,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse(
        "time",
        TIME_SPECS,
        args,
        ParseOptions {
            stop_at_first_positional: true,
            ..Default::default()
        },
    ) {
        Ok(p) => p,
        Err(e) => {
            pipe_bytes(stdout, stderr, b"", format!("{e}\n").as_bytes());
            return 2;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "time",
            "[-p] [--] COMMAND [ARG]...",
            "Time a command and report elapsed wall-clock time on stderr.",
            TIME_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let posix = parsed.has("posix");
    let rest = parsed.into_positionals();
    if rest.is_empty() {
        pipe_bytes(stdout, stderr, b"", b"time: missing command\n");
        return 2;
    }
    let start = Instant::now();
    let (code, o, e, used_ext) = dispatch_subcommand(&rest[0], &rest[1..], cwd, env, ctx, stdin);
    let elapsed = start.elapsed();
    if used_ext {
        ctx.stats.used_external.store(true, Ordering::Relaxed);
    }
    let timing = if posix {
        format!("real {:.3}\nuser 0.000\nsys 0.000\n", elapsed.as_secs_f64())
    } else {
        format!("real\t{}ms\nuser\t0ms\nsys\t0ms\n", elapsed.as_millis())
    };
    let mut full_err = e;
    full_err.push_str(&timing);
    pipe_bytes(stdout, stderr, o.as_bytes(), full_err.as_bytes());
    code
}

pub struct FoldCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for FoldCommand {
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
                run_fold_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn wrap_fold_line(line: &str, width: usize, break_spaces: bool, by_bytes: bool, out: &mut String) {
    if line.is_empty() {
        out.push('\n');
        return;
    }
    let mut rest = line;
    while !rest.is_empty() {
        let mut count = 0usize;
        let mut split_idx = None;
        let mut last_space_end = None;
        for (idx, ch) in rest.char_indices() {
            let step = if by_bytes { ch.len_utf8() } else { 1 };
            if count > 0 && count + step > width {
                split_idx = Some(idx);
                break;
            }
            count += step;
            if break_spaces && (ch == ' ' || ch == '\t') {
                last_space_end = Some(idx + ch.len_utf8());
            }
            if count >= width {
                let next_idx = idx + ch.len_utf8();
                if next_idx < rest.len() {
                    split_idx = Some(next_idx);
                }
                break;
            }
        }
        let cut = match split_idx {
            Some(idx) => {
                if break_spaces {
                    if let Some(sp) = last_space_end {
                        if sp > 0 { sp } else { idx }
                    } else {
                        idx
                    }
                } else {
                    idx
                }
            }
            None => rest.len(),
        };
        out.push_str(&rest[..cut]);
        out.push('\n');
        rest = &rest[cut..];
    }
}

const FOLD_SPECS: &[FlagSpec] = &[
    FlagSpec::flag("spaces", Some('s'), Some("spaces")),
    FlagSpec::flag("bytes", Some('b'), Some("bytes")),
    FlagSpec::usize_range("width", Some('w'), Some("width"), 1, usize::MAX),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_fold_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("fold", FOLD_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "fold",
            "[OPTIONS] [FILE...]",
            "Wrap each input line to fit in specified width.",
            FOLD_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let width = parsed.last_usize("width").unwrap_or(80);
    let break_spaces = parsed.has("spaces");
    let by_bytes = parsed.has("bytes");
    let files = parsed.into_positionals();

    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "fold", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };
    let mut out = String::new();
    for line in lines {
        wrap_fold_line(line.trim_end_matches('\r'), width, break_spaces, by_bytes, &mut out);
    }
    pipe_bytes(stdout, stderr, out.as_bytes(), b"");
    0
}

pub struct CompactCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for CompactCommand {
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
                run_compact_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const COMPACT_SPECS: &[FlagSpec] = &[FlagSpec::flag("help", Some('h'), Some("help"))];

pub(crate) fn run_compact_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("compact", COMPACT_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 1;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "compact",
            "[OPTIONS] [FILE...]",
            "Strip ANSI escapes and collapse repetitive log lines.",
            COMPACT_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }
    let files = parsed.into_positionals();
    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "compact", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };
    let clean = output::strip_ansi(&lines.join("\n"));
    let folded = output::fold_compact(&clean);
    pipe_bytes(stdout, stderr, folded.as_bytes(), b"");
    if !folded.is_empty() && !folded.ends_with('\n') {
        let _ = stdout.write_all(b"\n");
    }
    0
}

// ============================================================================
// Mini-`awk` (field extraction, regex patterns, associative aggregation)
// ============================================================================

pub struct AwkCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for AwkCommand {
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
                run_awk_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

const MAX_EVAL_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq)]
enum AwkTok {
    Ident(String),
    Str(String),
    Regex(String),
    Num(f64),
    Sym(String),
    Newline,
}

#[derive(Clone, Debug)]
enum AwkPat {
    Always,
    Begin,
    End,
    Regex(grep_regex::RegexMatcher),
    Expr(AwkExpr),
    Range(AwkExpr, AwkExpr),
}

#[derive(Clone, Debug)]
struct AwkRule {
    pat: AwkPat,
    body: Vec<AwkStmt>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AwkUnaryOp {
    Neg,
    Pos,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AwkBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Concat,
    Lt,
    Le,
    Eq,
    Ne,
    Ge,
    Gt,
    Match,
    NotMatch,
    And,
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AwkAssignOp {
    Assign,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

#[derive(Clone, Debug)]
enum AwkLValue {
    Var(String),
    Field(Box<AwkExpr>),
    ArrElem { arr: String, keys: Vec<AwkExpr> },
}

#[derive(Clone, Debug)]
enum AwkExpr {
    Num(f64),
    Str(String),
    Regex(String),
    Var(String),
    Field(Box<AwkExpr>),
    Index { arr: String, keys: Vec<AwkExpr> },
    In { keys: Vec<AwkExpr>, arr: String },
    Unary { op: AwkUnaryOp, expr: Box<AwkExpr> },
    PreInc { target: AwkLValue, delta: f64 },
    PostInc { target: AwkLValue, delta: f64 },
    BinOp { op: AwkBinOp, lhs: Box<AwkExpr>, rhs: Box<AwkExpr> },
    Ternary { cond: Box<AwkExpr>, then_e: Box<AwkExpr>, else_e: Box<AwkExpr> },
    Assign { target: AwkLValue, op: AwkAssignOp, rhs: Box<AwkExpr> },
    Call { name: String, args: Vec<AwkExpr> },
}

#[derive(Clone, Debug)]
enum AwkStmt {
    Print(Vec<AwkExpr>),
    Printf(Vec<AwkExpr>),
    Delete { arr: String, keys: Option<Vec<AwkExpr>> },
    If { cond: AwkExpr, then_b: Vec<AwkStmt>, else_b: Vec<AwkStmt> },
    ForIn { var: String, arr: String, body: Vec<AwkStmt> },
    ForC {
        init: Option<Box<AwkStmt>>,
        cond: Option<AwkExpr>,
        step: Option<Box<AwkStmt>>,
        body: Vec<AwkStmt>,
    },
    While { cond: AwkExpr, body: Vec<AwkStmt> },
    Break,
    Continue,
    Next,
    Exit(Option<AwkExpr>),
    ExprStmt(AwkExpr),
    Noop,
}

impl Drop for AwkExpr {
    fn drop(&mut self) {
        fn drain_lvalue(lv: &mut AwkLValue, stack: &mut Vec<AwkExpr>) {
            match lv {
                AwkLValue::Var(_) => {}
                AwkLValue::Field(inner) => {
                    stack.push(std::mem::replace(inner.as_mut(), AwkExpr::Num(0.0)));
                }
                AwkLValue::ArrElem { keys, .. } => {
                    stack.extend(std::mem::take(keys));
                }
            }
        }
        fn drain_expr(expr: &mut AwkExpr, stack: &mut Vec<AwkExpr>) {
            match expr {
                AwkExpr::Num(_) | AwkExpr::Str(_) | AwkExpr::Regex(_) | AwkExpr::Var(_) => {}
                AwkExpr::Field(inner) | AwkExpr::Unary { expr: inner, .. } => {
                    stack.push(std::mem::replace(inner.as_mut(), AwkExpr::Num(0.0)));
                }
                AwkExpr::Index { keys, .. } | AwkExpr::In { keys, .. } => {
                    stack.extend(std::mem::take(keys));
                }
                AwkExpr::PreInc { target, .. } | AwkExpr::PostInc { target, .. } => {
                    drain_lvalue(target, stack);
                }
                AwkExpr::BinOp { lhs, rhs, .. } => {
                    stack.push(std::mem::replace(lhs.as_mut(), AwkExpr::Num(0.0)));
                    stack.push(std::mem::replace(rhs.as_mut(), AwkExpr::Num(0.0)));
                }
                AwkExpr::Ternary { cond, then_e, else_e } => {
                    stack.push(std::mem::replace(cond.as_mut(), AwkExpr::Num(0.0)));
                    stack.push(std::mem::replace(then_e.as_mut(), AwkExpr::Num(0.0)));
                    stack.push(std::mem::replace(else_e.as_mut(), AwkExpr::Num(0.0)));
                }
                AwkExpr::Assign { target, rhs, .. } => {
                    drain_lvalue(target, stack);
                    stack.push(std::mem::replace(rhs.as_mut(), AwkExpr::Num(0.0)));
                }
                AwkExpr::Call { args, .. } => {
                    stack.extend(std::mem::take(args));
                }
            }
        }
        let mut stack = Vec::new();
        drain_expr(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_expr(&mut node, &mut stack);
        }
    }
}

impl Drop for AwkStmt {
    fn drop(&mut self) {
        fn drain_stmt(stmt: &mut AwkStmt, stack: &mut Vec<AwkStmt>) {
            match stmt {
                AwkStmt::If { then_b, else_b, .. } => {
                    stack.extend(std::mem::take(then_b));
                    stack.extend(std::mem::take(else_b));
                }
                AwkStmt::ForIn { body, .. } | AwkStmt::While { body, .. } => {
                    stack.extend(std::mem::take(body));
                }
                AwkStmt::ForC { init, step, body, .. } => {
                    if let Some(s) = init.take() {
                        stack.push(*s);
                    }
                    if let Some(s) = step.take() {
                        stack.push(*s);
                    }
                    stack.extend(std::mem::take(body));
                }
                AwkStmt::Print(_)
                | AwkStmt::Printf(_)
                | AwkStmt::Delete { .. }
                | AwkStmt::Break
                | AwkStmt::Continue
                | AwkStmt::Next
                | AwkStmt::Exit(_)
                | AwkStmt::ExprStmt(_)
                | AwkStmt::Noop => {}
            }
        }
        let mut stack = Vec::new();
        drain_stmt(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_stmt(&mut node, &mut stack);
        }
    }
}

#[derive(Clone, Debug, Default)]
enum AwkVal {
    #[default]
    Uninit,
    Num(f64),
    Str(String),
    NumStr(String, f64),
}

impl AwkVal {
    fn from_input(s: String) -> Self {
        if let Some(n) = parse_strict_awk_num(&s) {
            AwkVal::NumStr(s, n)
        } else {
            AwkVal::Str(s)
        }
    }

    fn as_num(&self) -> f64 {
        match self {
            AwkVal::Uninit => 0.0,
            AwkVal::Num(n) | AwkVal::NumStr(_, n) => *n,
            AwkVal::Str(s) => parse_awk_num_prefix(s),
        }
    }

    fn to_awk_str(&self) -> Cow<'_, str> {
        match self {
            AwkVal::Uninit => Cow::Borrowed(""),
            AwkVal::Num(n) => Cow::Owned(fmt_awk_num(*n)),
            AwkVal::Str(s) | AwkVal::NumStr(s, _) => Cow::Borrowed(s.as_str()),
        }
    }

    fn is_truthy(&self) -> bool {
        match self {
            AwkVal::Uninit => false,
            AwkVal::Num(n) | AwkVal::NumStr(_, n) => *n != 0.0 && !n.is_nan(),
            AwkVal::Str(s) => !s.is_empty(),
        }
    }

    fn is_numeric_for_cmp(&self) -> bool {
        matches!(self, AwkVal::Num(_) | AwkVal::NumStr(_, _))
    }
}

fn norm_zero(n: f64) -> f64 {
    if n == 0.0 { 0.0 } else { n }
}

fn parse_awk_num_span(s: &str) -> Option<(f64, usize)> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let start = i;
    if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
        i += 1;
    }
    let mut has_digits = false;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        has_digits = true;
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'.' {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_digits = true;
            i += 1;
        }
    }
    if !has_digits {
        return None;
    }
    if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
        let exp_start = i;
        i += 1;
        if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
            i += 1;
        }
        let mut exp_digits = false;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            exp_digits = true;
            i += 1;
        }
        if !exp_digits {
            i = exp_start;
        }
    }
    let f = s[start..i].parse::<f64>().ok()?;
    if f.is_finite() {
        Some((norm_zero(f), i))
    } else {
        None
    }
}

fn parse_strict_awk_num(s: &str) -> Option<f64> {
    let (n, end) = parse_awk_num_span(s)?;
    if s[end..].trim().is_empty() {
        Some(n)
    } else {
        None
    }
}

fn parse_awk_num_prefix(s: &str) -> f64 {
    parse_awk_num_span(s).map(|(n, _)| n).unwrap_or(0.0)
}

fn awk_cmp(a: &AwkVal, b: &AwkVal) -> std::cmp::Ordering {
    match (a, b) {
        (AwkVal::Uninit, AwkVal::Uninit) => std::cmp::Ordering::Equal,
        (AwkVal::Uninit, AwkVal::Num(n)) | (AwkVal::Uninit, AwkVal::NumStr(_, n)) => {
            0.0f64.total_cmp(&norm_zero(*n))
        }
        (AwkVal::Num(n), AwkVal::Uninit) | (AwkVal::NumStr(_, n), AwkVal::Uninit) => {
            norm_zero(*n).total_cmp(&0.0)
        }
        (AwkVal::Uninit, AwkVal::Str(s)) => "".cmp(s.as_str()),
        (AwkVal::Str(s), AwkVal::Uninit) => s.as_str().cmp(""),
        _ if a.is_numeric_for_cmp() && b.is_numeric_for_cmp() => {
            norm_zero(a.as_num()).total_cmp(&norm_zero(b.as_num()))
        }
        _ => a.to_awk_str().cmp(&b.to_awk_str()),
    }
}

fn unescape_awk_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('a') => out.push('\x07'),
            Some('b') => out.push('\x08'),
            Some('f') => out.push('\x0c'),
            Some('v') => out.push('\x0b'),
            Some('\\') => out.push('\\'),
            Some('"') => out.push('"'),
            Some('\'') => out.push('\''),
            Some('/') => out.push('/'),
            Some(d @ '0'..='7') => {
                let val = decode_octal_byte(d, &mut chars, false);
                push_byte_escape_run(&mut out, val, &mut chars, false);
            }
            Some('x') => {
                if let Some(v) = decode_printf_hex(&mut chars, 2) {
                    push_byte_escape_run(&mut out, v, &mut chars, false);
                } else {
                    out.push('x');
                }
            }
            Some(other) => out.push(other),
            None => out.push('\\'),
        }
    }
    out
}

const MAX_AWK_REGEX_CACHE: usize = 256;
/// Upper bound for `$N = v` / `NF = n`: one assignment must not allocate an
/// unbounded field vector (`$2000000000 = 1` would otherwise OOM).
const MAX_AWK_FIELD_IDX: usize = 1_000_000;

struct AwkVm {
    vars: HashMap<String, AwkVal>,
    arrays: HashMap<String, HashMap<String, AwkVal>>,
    pinned: u8,
    fields: Vec<AwkVal>,
    field_count: usize,
    nr: usize,
    fnr: usize,
    fs: String,
    ofs: String,
    subsep: String,
    out: String,
    next_flag: bool,
    break_flag: bool,
    continue_flag: bool,
    exit_code: Option<i32>,
    regex_cache: HashMap<String, Result<Arc<grep_regex::RegexMatcher>, String>>,
    stats: Option<Arc<ExecStats>>,
}

impl Default for AwkVm {
    fn default() -> Self {
        Self {
            vars: HashMap::new(),
            arrays: HashMap::new(),
            pinned: 0,
            fields: Vec::new(),
            field_count: 0,
            nr: 0,
            fnr: 0,
            fs: " ".to_string(),
            ofs: " ".to_string(),
            subsep: "\x1c".to_string(),
            out: String::new(),
            next_flag: false,
            break_flag: false,
            continue_flag: false,
            exit_code: None,
            regex_cache: HashMap::new(),
            stats: None,
        }
    }
}

impl AwkVm {
    fn aborted(&self) -> bool {
        self.stats
            .as_ref()
            .is_some_and(|s| s.abort_flag.load(Ordering::Relaxed))
    }

    fn get_or_compile_regex(&mut self, pat: &str) -> Result<Arc<grep_regex::RegexMatcher>, String> {
        if let Some(cached) = self.regex_cache.get(pat) {
            return cached.clone();
        }
        let compiled = RegexMatcherBuilder::new()
            .build(pat)
            .map(Arc::new)
            .map_err(|e| format!("awk: invalid regex /{pat}/: {e}"));
        if self.regex_cache.len() >= MAX_AWK_REGEX_CACHE {
            self.regex_cache.clear();
        }
        self.regex_cache.insert(pat.to_string(), compiled.clone());
        compiled
    }

    fn write_field_slot(fields: &mut Vec<AwkVal>, cursor: &mut usize, part: &str) {
        let idx = *cursor;
        *cursor += 1;
        if idx >= fields.len() {
            fields.push(AwkVal::from_input(part.to_string()));
            return;
        }
        let old = std::mem::replace(&mut fields[idx], AwkVal::Uninit);
        let buf = match old {
            AwkVal::Str(mut s) | AwkVal::NumStr(mut s, _) => {
                s.clear();
                s.push_str(part);
                s
            }
            AwkVal::Uninit | AwkVal::Num(_) => part.to_string(),
        };
        fields[idx] = AwkVal::from_input(buf);
    }

    fn split_fields(&mut self, line: &str) {
        let mut cursor = 0usize;
        Self::write_field_slot(&mut self.fields, &mut cursor, line);
        if self.fs == " " {
            for part in line.split_whitespace() {
                Self::write_field_slot(&mut self.fields, &mut cursor, part);
            }
        } else if self.fs.chars().count() == 1 {
            if !line.is_empty() {
                let delim = self.fs.chars().next().unwrap();
                for part in line.split(delim) {
                    Self::write_field_slot(&mut self.fields, &mut cursor, part);
                }
            }
        } else {
            let fs_pat = self.fs.clone();
            if let Ok(rm) = self.get_or_compile_regex(&fs_pat) {
                if !line.is_empty() {
                    let mut last = 0usize;
                    let _ = rm.find_iter(line.as_bytes(), |m| {
                        if m.end() <= m.start() || m.start() < last {
                            return true;
                        }
                        if let Some(seg) = line.get(last..m.start()) {
                            Self::write_field_slot(&mut self.fields, &mut cursor, seg);
                            last = m.end();
                            true
                        } else {
                            false
                        }
                    });
                    Self::write_field_slot(
                        &mut self.fields,
                        &mut cursor,
                        line.get(last..).unwrap_or(""),
                    );
                }
            } else if !line.is_empty() {
                for part in line.split(&fs_pat) {
                    Self::write_field_slot(&mut self.fields, &mut cursor, part);
                }
            }
        }
        self.field_count = cursor;
        if self.fields.len() > 4096 && cursor < 128 {
            self.fields.truncate(128);
            self.fields.shrink_to(128);
        }
        self.pinned &= !awk_pin("NF");
    }

    fn field_val(&self, idx: usize) -> AwkVal {
        if idx < self.field_count {
            self.fields[idx].clone()
        } else {
            AwkVal::Uninit
        }
    }

    fn field_str(&self, idx: usize) -> Cow<'_, str> {
        if idx < self.field_count {
            self.fields[idx].to_awk_str()
        } else {
            Cow::Borrowed("")
        }
    }

    fn set_field(&mut self, idx: usize, val: AwkVal) -> Result<(), String> {
        if idx > MAX_AWK_FIELD_IDX {
            return Err(format!(
                "awk: field index {idx} exceeds maximum ({MAX_AWK_FIELD_IDX})"
            ));
        }
        if idx == 0 {
            let s = val.to_awk_str().into_owned();
            self.split_fields(&s);
            return Ok(());
        }
        if idx >= self.field_count {
            if self.fields.len() <= idx {
                self.fields.resize(idx + 1, AwkVal::Str(String::new()));
            }
            for slot in &mut self.fields[self.field_count..idx] {
                *slot = AwkVal::Str(String::new());
            }
            self.field_count = idx + 1;
        }
        self.fields[idx] = val;
        let rebuilt = self.fields[1..self.field_count]
            .iter()
            .map(|v| v.to_awk_str())
            .collect::<Vec<_>>()
            .join(&self.ofs);
        if self.field_count == 0 {
            self.fields.push(AwkVal::Str(rebuilt));
            self.field_count = 1;
        } else {
            self.fields[0] = AwkVal::from_input(rebuilt);
        }
        self.pinned &= !awk_pin("NF");
        Ok(())
    }

    /// POSIX `NF = n`: truncates or pads (with empty fields) the record and
    /// rebuilds `$0` with `OFS`; `NF` then keeps tracking the field count.
    fn set_nf(&mut self, val: &AwkVal) -> Result<(), String> {
        let new_nf = awk_record_no_seed(val);
        if new_nf > MAX_AWK_FIELD_IDX {
            return Err(format!(
                "awk: NF value {new_nf} exceeds maximum ({MAX_AWK_FIELD_IDX})"
            ));
        }
        let new_count = new_nf + 1;
        if self.fields.len() < new_count {
            self.fields.resize(new_count, AwkVal::Str(String::new()));
        }
        if new_count > self.field_count {
            for slot in &mut self.fields[self.field_count..new_count] {
                *slot = AwkVal::Str(String::new());
            }
        }
        self.field_count = new_count;
        let rebuilt = self.fields[1..new_count]
            .iter()
            .map(|v| v.to_awk_str())
            .collect::<Vec<_>>()
            .join(&self.ofs);
        self.fields[0] = AwkVal::from_input(rebuilt);
        self.pinned &= !awk_pin("NF");
        self.vars.remove("NF");
        Ok(())
    }

    fn get_var(&self, name: &str) -> AwkVal {
        let pin = awk_pin(name);
        if pin != 0 && (self.pinned & pin) == 0 {
            let n = match name {
                "NR" => self.nr as f64,
                "FNR" => self.fnr as f64,
                _ => self.field_count.saturating_sub(1) as f64,
            };
            return AwkVal::Num(n);
        }
        match name {
            "FS" if !self.vars.contains_key("FS") => AwkVal::Str(self.fs.clone()),
            "OFS" if !self.vars.contains_key("OFS") => AwkVal::Str(self.ofs.clone()),
            "SUBSEP" if !self.vars.contains_key("SUBSEP") => AwkVal::Str(self.subsep.clone()),
            _ => self.vars.get(name).cloned().unwrap_or(AwkVal::Uninit),
        }
    }

    fn set_var(&mut self, name: String, val: AwkVal) {
        self.pinned |= awk_pin(&name);
        if name == "FS" {
            self.fs = val.to_awk_str().into_owned();
        } else if name == "OFS" {
            self.ofs = val.to_awk_str().into_owned();
        } else if name == "SUBSEP" {
            self.subsep = val.to_awk_str().into_owned();
        } else if name == "NR" {
            self.nr = awk_record_no_seed(&val);
        } else if name == "FNR" {
            self.fnr = awk_record_no_seed(&val);
        }
        self.vars.insert(name, val);
    }

    fn get_arr(&self, name: &str, key: &str) -> AwkVal {
        self.arrays
            .get(name)
            .and_then(|m| m.get(key))
            .cloned()
            .unwrap_or(AwkVal::Uninit)
    }

    fn set_arr(&mut self, name: &str, key: String, val: AwkVal) {
        self.arrays.entry(name.to_string()).or_default().insert(key, val);
    }

    fn match_regex(&mut self, pat: &str, hay: &str) -> Result<bool, String> {
        let rm = self.get_or_compile_regex(pat)?;
        Ok(rm.is_match(hay.as_bytes()).unwrap_or(false))
    }

    fn eval_keys(&mut self, keys: &[AwkExpr], depth: usize) -> Result<String, String> {
        if keys.len() == 1 {
            return Ok(self.eval_expr(&keys[0], depth + 1)?.to_awk_str().into_owned());
        }
        let mut parts = Vec::with_capacity(keys.len());
        for k in keys {
            parts.push(self.eval_expr(k, depth + 1)?.to_awk_str().into_owned());
        }
        Ok(parts.join(&self.subsep))
    }

    fn eval_lvalue_get(&mut self, lv: &AwkLValue, depth: usize) -> Result<(AwkVal, Option<String>, Option<usize>), String> {
        match lv {
            AwkLValue::Var(name) => Ok((self.get_var(name), None, None)),
            AwkLValue::Field(idx_expr) => {
                let raw = self.eval_expr(idx_expr, depth + 1)?.as_num();
                let idx = if raw < 0.0 || !raw.is_finite() { 0 } else { raw as usize };
                Ok((self.field_val(idx), None, Some(idx)))
            }
            AwkLValue::ArrElem { arr, keys } => {
                let key = self.eval_keys(keys, depth + 1)?;
                let val = self.get_arr(arr, &key);
                Ok((val, Some(key), None))
            }
        }
    }

    fn eval_lvalue_set(
        &mut self,
        lv: &AwkLValue,
        key_opt: Option<String>,
        idx_opt: Option<usize>,
        val: AwkVal,
    ) -> Result<(), String> {
        match lv {
            AwkLValue::Var(name) if name == "NF" => self.set_nf(&val)?,
            AwkLValue::Var(name) => self.set_var(name.clone(), val),
            AwkLValue::Field(_) => self.set_field(idx_opt.unwrap_or(0), val)?,
            AwkLValue::ArrElem { arr, .. } => self.set_arr(arr, key_opt.unwrap_or_default(), val),
        }
        Ok(())
    }

    fn eval_expr(&mut self, expr: &AwkExpr, depth: usize) -> Result<AwkVal, String> {
        if self.aborted() {
            return Err("awk: aborted".into());
        }
        if depth > MAX_EVAL_DEPTH {
            return Err("awk: expression nesting exceeds maximum depth".into());
        }
        match expr {
            AwkExpr::Num(n) => Ok(AwkVal::Num(*n)),
            AwkExpr::Str(s) => Ok(AwkVal::Str(s.clone())),
            AwkExpr::Regex(r) => {
                let line = self.field_str(0).into_owned();
                let m = self.match_regex(r, &line)?;
                Ok(AwkVal::Num(if m { 1.0 } else { 0.0 }))
            }
            AwkExpr::Var(name) => Ok(self.get_var(name)),
            AwkExpr::Field(idx_expr) => {
                let raw = self.eval_expr(idx_expr, depth + 1)?.as_num();
                let idx = if raw < 0.0 || !raw.is_finite() { 0 } else { raw as usize };
                Ok(self.field_val(idx))
            }
            AwkExpr::Index { arr, keys } => {
                let key = self.eval_keys(keys, depth + 1)?;
                Ok(self.get_arr(arr, &key))
            }
            AwkExpr::In { keys, arr } => {
                let key = self.eval_keys(keys, depth + 1)?;
                let has = self.arrays.get(arr).is_some_and(|m| m.contains_key(&key));
                Ok(AwkVal::Num(if has { 1.0 } else { 0.0 }))
            }
            AwkExpr::Unary { op, expr } => {
                let v = self.eval_expr(expr, depth + 1)?;
                Ok(match op {
                    AwkUnaryOp::Neg => AwkVal::Num(-v.as_num()),
                    AwkUnaryOp::Pos => AwkVal::Num(v.as_num()),
                    AwkUnaryOp::Not => AwkVal::Num(if v.is_truthy() { 0.0 } else { 1.0 }),
                })
            }
            AwkExpr::PreInc { target, delta } => {
                let (cur, key_opt, idx_opt) = self.eval_lvalue_get(target, depth + 1)?;
                let next = AwkVal::Num(cur.as_num() + *delta);
                self.eval_lvalue_set(target, key_opt, idx_opt, next.clone())?;
                Ok(next)
            }
            AwkExpr::PostInc { target, delta } => {
                let (cur, key_opt, idx_opt) = self.eval_lvalue_get(target, depth + 1)?;
                let old_num = cur.as_num();
                let next = AwkVal::Num(old_num + *delta);
                self.eval_lvalue_set(target, key_opt, idx_opt, next)?;
                Ok(AwkVal::Num(old_num))
            }
            AwkExpr::Assign { target, op, rhs } => {
                if *op == AwkAssignOp::Assign {
                    let rval = self.eval_expr(rhs, depth + 1)?;
                    let (_, key_opt, idx_opt) = self.eval_lvalue_get(target, depth + 1)?;
                    self.eval_lvalue_set(target, key_opt, idx_opt, rval.clone())?;
                    Ok(rval)
                } else {
                    let (cur, key_opt, idx_opt) = self.eval_lvalue_get(target, depth + 1)?;
                    let rval = self.eval_expr(rhs, depth + 1)?;
                    let a = cur.as_num();
                    let b = rval.as_num();
                    let v = match op {
                        AwkAssignOp::Add => a + b,
                        AwkAssignOp::Sub => a - b,
                        AwkAssignOp::Mul => a * b,
                        AwkAssignOp::Div => {
                            if b == 0.0 {
                                return Err("awk: division by zero".into());
                            }
                            a / b
                        }
                        AwkAssignOp::Mod => {
                            if b == 0.0 {
                                return Err("awk: modulo by zero".into());
                            }
                            a % b
                        }
                        AwkAssignOp::Pow => a.powf(b),
                        AwkAssignOp::Assign => unreachable!(),
                    };
                    let nv = AwkVal::Num(v);
                    self.eval_lvalue_set(target, key_opt, idx_opt, nv.clone())?;
                    Ok(nv)
                }
            }
            AwkExpr::Ternary { cond, then_e, else_e } => {
                if self.eval_expr(cond, depth + 1)?.is_truthy() {
                    self.eval_expr(then_e, depth + 1)
                } else {
                    self.eval_expr(else_e, depth + 1)
                }
            }
            AwkExpr::BinOp { op, lhs, rhs } => match op {
                AwkBinOp::Or => {
                    if self.eval_expr(lhs, depth + 1)?.is_truthy() {
                        Ok(AwkVal::Num(1.0))
                    } else {
                        Ok(AwkVal::Num(if self.eval_expr(rhs, depth + 1)?.is_truthy() { 1.0 } else { 0.0 }))
                    }
                }
                AwkBinOp::And => {
                    if !self.eval_expr(lhs, depth + 1)?.is_truthy() {
                        Ok(AwkVal::Num(0.0))
                    } else {
                        Ok(AwkVal::Num(if self.eval_expr(rhs, depth + 1)?.is_truthy() { 1.0 } else { 0.0 }))
                    }
                }
                AwkBinOp::Match | AwkBinOp::NotMatch => {
                    let lv = self.eval_expr(lhs, depth + 1)?.to_awk_str().into_owned();
                    let pat = match rhs.as_ref() {
                        AwkExpr::Regex(r) => r.clone(),
                        _ => self.eval_expr(rhs, depth + 1)?.to_awk_str().into_owned(),
                    };
                    let matched = self.match_regex(&pat, &lv)?;
                    let ok = if *op == AwkBinOp::Match { matched } else { !matched };
                    Ok(AwkVal::Num(if ok { 1.0 } else { 0.0 }))
                }
                AwkBinOp::Concat => {
                    let l = self.eval_expr(lhs, depth + 1)?.to_awk_str().into_owned();
                    let r = self.eval_expr(rhs, depth + 1)?.to_awk_str().into_owned();
                    Ok(AwkVal::Str(format!("{l}{r}")))
                }
                AwkBinOp::Lt | AwkBinOp::Le | AwkBinOp::Eq | AwkBinOp::Ne | AwkBinOp::Ge | AwkBinOp::Gt => {
                    let l = self.eval_expr(lhs, depth + 1)?;
                    let r = self.eval_expr(rhs, depth + 1)?;
                    let ord = awk_cmp(&l, &r);
                    let res = match op {
                        AwkBinOp::Lt => ord == std::cmp::Ordering::Less,
                        AwkBinOp::Le => ord != std::cmp::Ordering::Greater,
                        AwkBinOp::Eq => ord == std::cmp::Ordering::Equal,
                        AwkBinOp::Ne => ord != std::cmp::Ordering::Equal,
                        AwkBinOp::Ge => ord != std::cmp::Ordering::Less,
                        AwkBinOp::Gt => ord == std::cmp::Ordering::Greater,
                        _ => false,
                    };
                    Ok(AwkVal::Num(if res { 1.0 } else { 0.0 }))
                }
                AwkBinOp::Add | AwkBinOp::Sub | AwkBinOp::Mul | AwkBinOp::Div | AwkBinOp::Mod | AwkBinOp::Pow => {
                    let a = self.eval_expr(lhs, depth + 1)?.as_num();
                    let b = self.eval_expr(rhs, depth + 1)?.as_num();
                    let v = match op {
                        AwkBinOp::Add => a + b,
                        AwkBinOp::Sub => a - b,
                        AwkBinOp::Mul => a * b,
                        AwkBinOp::Div => {
                            if b == 0.0 {
                                return Err("awk: division by zero".into());
                            }
                            a / b
                        }
                        AwkBinOp::Mod => {
                            if b == 0.0 {
                                return Err("awk: modulo by zero".into());
                            }
                            a % b
                        }
                        AwkBinOp::Pow => a.powf(b),
                        _ => unreachable!(),
                    };
                    Ok(AwkVal::Num(v))
                }
            },
            AwkExpr::Call { name, args } => self.call_builtin(name, args, depth + 1),
        }
    }

    fn call_builtin(&mut self, name: &str, args: &[AwkExpr], depth: usize) -> Result<AwkVal, String> {
        match name {
            "length" => {
                if let Some(AwkExpr::Var(arr_name)) = args.first() {
                    if args.len() == 1 && self.arrays.contains_key(arr_name) {
                        return Ok(AwkVal::Num(self.arrays[arr_name].len() as f64));
                    }
                }
                let s = if let Some(arg) = args.first() {
                    self.eval_expr(arg, depth + 1)?.to_awk_str().into_owned()
                } else {
                    self.field_str(0).into_owned()
                };
                Ok(AwkVal::Num(s.chars().count() as f64))
            }
            "tolower" => {
                let s = match args.first() {
                    Some(a) => self.eval_expr(a, depth + 1)?.to_awk_str().to_lowercase(),
                    None => self.field_str(0).to_lowercase(),
                };
                Ok(AwkVal::Str(s))
            }
            "toupper" => {
                let s = match args.first() {
                    Some(a) => self.eval_expr(a, depth + 1)?.to_awk_str().to_uppercase(),
                    None => self.field_str(0).to_uppercase(),
                };
                Ok(AwkVal::Str(s))
            }
            "int" => {
                let v = match args.first() {
                    Some(a) => self.eval_expr(a, depth + 1)?.as_num().trunc(),
                    None => 0.0,
                };
                Ok(AwkVal::Num(v))
            }
            "sprintf" => {
                let Some(fmt_e) = args.first() else {
                    return Err("awk: sprintf requires a format string".into());
                };
                let fmt = self.eval_expr(fmt_e, depth + 1)?.to_awk_str().into_owned();
                let mut vals = Vec::with_capacity(args.len().saturating_sub(1));
                for a in &args[1..] {
                    vals.push(self.eval_expr(a, depth + 1)?.to_awk_str().into_owned());
                }
                Ok(AwkVal::Str(format_printf_inner(&fmt, &vals, false, false)))
            }
            "substr" => {
                if args.len() < 2 {
                    return Err("awk: substr requires at least 2 arguments".into());
                }
                let s = self.eval_expr(&args[0], depth + 1)?.to_awk_str().into_owned();
                let raw_start = self.eval_expr(&args[1], depth + 1)?.as_num() as isize;
                let start = raw_start.max(1) as usize - 1;
                let len = if let Some(le) = args.get(2) {
                    Some((self.eval_expr(le, depth + 1)?.as_num() as isize).max(0) as usize)
                } else {
                    None
                };
                let chars: Vec<char> = s.chars().collect();
                let sub = if start >= chars.len() {
                    String::new()
                } else if let Some(l) = len {
                    let end = start.saturating_add(l).min(chars.len());
                    chars[start..end].iter().collect()
                } else {
                    chars[start..].iter().collect()
                };
                Ok(AwkVal::Str(sub))
            }
            "index" => {
                if args.len() < 2 {
                    return Err("awk: index requires 2 arguments".into());
                }
                let hay = self.eval_expr(&args[0], depth + 1)?.to_awk_str().into_owned();
                let needle = self.eval_expr(&args[1], depth + 1)?.to_awk_str().into_owned();
                let pos = hay
                    .find(&needle)
                    .map(|b| hay[..b].chars().count() + 1)
                    .unwrap_or(0);
                Ok(AwkVal::Num(pos as f64))
            }
            "match" => {
                if args.len() < 2 {
                    return Err("awk: match requires 2 arguments".into());
                }
                let hay = self.eval_expr(&args[0], depth + 1)?.to_awk_str().into_owned();
                let pat = match &args[1] {
                    AwkExpr::Regex(r) => r.clone(),
                    other => self.eval_expr(other, depth + 1)?.to_awk_str().into_owned(),
                };
                if let Ok(rm) = self.get_or_compile_regex(&pat) {
                    if let Ok(Some(m)) = rm.find(hay.as_bytes()) {
                        if hay.is_char_boundary(m.start()) && hay.is_char_boundary(m.end()) {
                            let rstart = hay[..m.start()].chars().count() + 1;
                            let rlen = hay[m.start()..m.end()].chars().count();
                            self.vars.insert("RSTART".into(), AwkVal::Num(rstart as f64));
                            self.vars.insert("RLENGTH".into(), AwkVal::Num(rlen as f64));
                            return Ok(AwkVal::Num(rstart as f64));
                        }
                    }
                }
                self.vars.insert("RSTART".into(), AwkVal::Num(0.0));
                self.vars.insert("RLENGTH".into(), AwkVal::Num(-1.0));
                Ok(AwkVal::Num(0.0))
            }
            "split" => {
                if args.len() < 2 {
                    return Err("awk: split requires at least 2 arguments".into());
                }
                let s = self.eval_expr(&args[0], depth + 1)?.to_awk_str().into_owned();
                let AwkExpr::Var(arr_name) = &args[1] else {
                    return Err("awk: split second argument must be an array".into());
                };
                let (sep, force_regex) = match args.get(2) {
                    Some(AwkExpr::Regex(r)) => (r.clone(), true),
                    Some(other) => (self.eval_expr(other, depth + 1)?.to_awk_str().into_owned(), false),
                    None => (self.fs.clone(), false),
                };
                let parts: Vec<String> = if s.is_empty() {
                    Vec::new()
                } else if !force_regex && sep == " " {
                    s.split_whitespace().map(|x| x.to_string()).collect()
                } else if !force_regex && sep.chars().count() == 1 {
                    let delim = sep.chars().next().unwrap();
                    s.split(delim).map(|x| x.to_string()).collect()
                } else if let Ok(rm) = self.get_or_compile_regex(&sep) {
                    let mut list = Vec::new();
                    let mut last = 0usize;
                    let _ = rm.find_iter(s.as_bytes(), |m| {
                        // Zero-length matches (`/ */` between letters) separate
                        // nothing: skip them instead of ending the scan early.
                        if m.end() <= m.start() || m.start() < last {
                            return true;
                        }
                        if let Some(seg) = s.get(last..m.start()) {
                            list.push(seg.to_string());
                            last = m.end();
                            return true;
                        }
                        false
                    });
                    list.push(s.get(last..).unwrap_or("").to_string());
                    list
                } else {
                    s.split(&sep).map(|x| x.to_string()).collect()
                };
                let count = parts.len();
                let map = self.arrays.entry(arr_name.clone()).or_default();
                map.clear();
                for (idx, part) in parts.into_iter().enumerate() {
                    map.insert((idx + 1).to_string(), AwkVal::from_input(part));
                }
                Ok(AwkVal::Num(count as f64))
            }
            "gsub" | "sub" => {
                if args.len() < 2 {
                    return Err(format!("awk: {name} requires at least 2 arguments"));
                }
                let global = name == "gsub";
                let pat = match &args[0] {
                    AwkExpr::Regex(r) => r.clone(),
                    other => self.eval_expr(other, depth + 1)?.to_awk_str().into_owned(),
                };
                let repl = self.eval_expr(&args[1], depth + 1)?.to_awk_str().into_owned();

                enum SubTarget {
                    WholeLine,
                    Var(String),
                    Arr(String, String),
                    Field(usize),
                    None,
                }

                let (orig, target_dest) = match args.get(2) {
                    None => (self.field_str(0).into_owned(), SubTarget::WholeLine),
                    Some(AwkExpr::Var(v)) => {
                        (self.get_var(v).to_awk_str().into_owned(), SubTarget::Var(v.clone()))
                    }
                    Some(AwkExpr::Index { arr, keys }) => {
                        let key = self.eval_keys(keys, depth + 1)?;
                        let orig = self.get_arr(arr, &key).to_awk_str().into_owned();
                        (orig, SubTarget::Arr(arr.clone(), key))
                    }
                    Some(AwkExpr::Field(idx_e)) => {
                        let raw = self.eval_expr(idx_e, depth + 1)?.as_num();
                        let idx = if raw < 0.0 || !raw.is_finite() { 0 } else { raw as usize };
                        (self.field_str(idx).into_owned(), SubTarget::Field(idx))
                    }
                    Some(other) => {
                        (self.eval_expr(other, depth + 1)?.to_awk_str().into_owned(), SubTarget::None)
                    }
                };

                let mut count = 0usize;
                let mut res = String::new();
                if let Ok(rm) = self.get_or_compile_regex(&pat) {
                    let mut last = 0usize;
                    let _ = rm.find_iter(orig.as_bytes(), |m| {
                        let (Some(prefix), Some(matched)) =
                            (orig.get(last..m.start()), orig.get(m.start()..m.end()))
                        else {
                            return false;
                        };
                        res.push_str(prefix);
                        res.push_str(&expand_awk_sub_repl(&repl, matched));
                        last = m.end();
                        count += 1;
                        global
                    });
                    res.push_str(orig.get(last..).unwrap_or(""));
                } else {
                    res = orig;
                }
                match target_dest {
                    SubTarget::WholeLine => self.split_fields(&res),
                    SubTarget::Var(v) if v == "NF" => self.set_nf(&AwkVal::from_input(res))?,
                    SubTarget::Var(v) => self.set_var(v, AwkVal::from_input(res)),
                    SubTarget::Arr(arr, key) => self.set_arr(&arr, key, AwkVal::from_input(res)),
                    SubTarget::Field(idx) => self.set_field(idx, AwkVal::from_input(res))?,
                    SubTarget::None => {}
                }
                Ok(AwkVal::Num(count as f64))
            }
            _ => Err(format!("awk: unsupported function '{name}'")),
        }
    }

    fn exec_block(&mut self, stmts: &[AwkStmt], depth: usize) -> Result<(), String> {
        if depth > MAX_EVAL_DEPTH {
            return Err("awk: statement nesting exceeds maximum depth".into());
        }
        for stmt in stmts {
            if self.next_flag
                || self.exit_code.is_some()
                || self.break_flag
                || self.continue_flag
                || self.aborted()
            {
                break;
            }
            match stmt {
                AwkStmt::Noop => {}
                AwkStmt::Print(exprs) => {
                    if exprs.is_empty() {
                        let f0 = self.field_str(0).into_owned();
                        self.out.push_str(&f0);
                        self.out.push('\n');
                    } else {
                        let mut vals = Vec::with_capacity(exprs.len());
                        for e in exprs {
                            vals.push(self.eval_expr(e, 0)?.to_awk_str().into_owned());
                        }
                        self.out.push_str(&vals.join(&self.ofs));
                        self.out.push('\n');
                    }
                }
                AwkStmt::Printf(exprs) => {
                    if !exprs.is_empty() {
                        let fmt = self.eval_expr(&exprs[0], 0)?.to_awk_str().into_owned();
                        let mut vals = Vec::with_capacity(exprs.len().saturating_sub(1));
                        for e in &exprs[1..] {
                            vals.push(self.eval_expr(e, 0)?.to_awk_str().into_owned());
                        }
                        self.out.push_str(&format_printf_inner(&fmt, &vals, false, false));
                    }
                }
                AwkStmt::If { cond, then_b, else_b } => {
                    if self.eval_expr(cond, 0)?.is_truthy() {
                        self.exec_block(then_b, depth + 1)?;
                    } else {
                        self.exec_block(else_b, depth + 1)?;
                    }
                }
                AwkStmt::ForIn { var, arr, body } => {
                    let mut keys: Vec<String> = self
                        .arrays
                        .get(arr)
                        .map(|m| m.keys().cloned().collect())
                        .unwrap_or_default();
                    keys.sort();
                    for k in keys {
                        if self.aborted() {
                            break;
                        }
                        self.set_var(var.clone(), AwkVal::from_input(k));
                        self.exec_block(body, depth + 1)?;
                        if self.break_flag {
                            self.break_flag = false;
                            break;
                        }
                        if self.continue_flag {
                            self.continue_flag = false;
                        }
                        if self.next_flag || self.exit_code.is_some() || self.aborted() {
                            break;
                        }
                    }
                }
                AwkStmt::ForC { init, cond, step, body } => {
                    if let Some(init_stmt) = init {
                        self.exec_block(std::slice::from_ref(init_stmt.as_ref()), depth + 1)?;
                    }
                    let mut guard = 0usize;
                    while guard < 100_000_000 {
                        if self.next_flag || self.exit_code.is_some() || self.aborted() {
                            break;
                        }
                        if let Some(c) = cond {
                            if !self.eval_expr(c, 0)?.is_truthy() {
                                break;
                            }
                        }
                        self.exec_block(body, depth + 1)?;
                        if self.break_flag {
                            self.break_flag = false;
                            break;
                        }
                        if self.continue_flag {
                            self.continue_flag = false;
                        }
                        if self.next_flag || self.exit_code.is_some() || self.aborted() {
                            break;
                        }
                        if let Some(step_stmt) = step {
                            self.exec_block(std::slice::from_ref(step_stmt.as_ref()), depth + 1)?;
                        }
                        guard += 1;
                    }
                    if guard >= 100_000_000 && !self.aborted() {
                        return Err("awk: loop iteration limit exceeded".into());
                    }
                }
                AwkStmt::While { cond, body } => {
                    let mut guard = 0usize;
                    while guard < 100_000_000 {
                        if self.next_flag || self.exit_code.is_some() || self.aborted() {
                            break;
                        }
                        if !self.eval_expr(cond, 0)?.is_truthy() {
                            break;
                        }
                        self.exec_block(body, depth + 1)?;
                        if self.break_flag {
                            self.break_flag = false;
                            break;
                        }
                        if self.continue_flag {
                            self.continue_flag = false;
                        }
                        guard += 1;
                    }
                    if guard >= 100_000_000 && !self.aborted() {
                        return Err("awk: loop iteration limit exceeded".into());
                    }
                }
                AwkStmt::Delete { arr, keys } => {
                    if let Some(key_exprs) = keys {
                        let key = self.eval_keys(key_exprs, 0)?;
                        if let Some(m) = self.arrays.get_mut(arr) {
                            m.remove(&key);
                        }
                    } else {
                        self.arrays.remove(arr);
                    }
                }
                AwkStmt::Break => self.break_flag = true,
                AwkStmt::Continue => self.continue_flag = true,
                AwkStmt::Next => self.next_flag = true,
                AwkStmt::Exit(code_expr) => {
                    let c = match code_expr {
                        Some(e) => self.eval_expr(e, 0)?.as_num() as i32,
                        None => 0,
                    };
                    self.exit_code = Some(c);
                }
                AwkStmt::ExprStmt(expr) => {
                    let _ = self.eval_expr(expr, 0)?;
                }
            }
        }
        Ok(())
    }
}

fn awk_pin(name: &str) -> u8 {
    match name {
        "NF" => 1,
        "NR" => 2,
        "FNR" => 4,
        _ => 0,
    }
}

fn awk_record_no_seed(val: &AwkVal) -> usize {
    let n = val.as_num();
    if n.is_finite() && n > 0.0 {
        n as usize
    } else {
        0
    }
}

fn fmt_awk_num(v: f64) -> String {
    let v = norm_zero(v);
    if v.is_finite() && (v - v.round()).abs() < 1e-12 && v.abs() < 1e15 {
        format!("{}", v.round() as i64)
    } else {
        format!("{v}")
    }
}

fn matching_close(toks: &[AwkTok], open_idx: usize, open_sym: &str, close_sym: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, tok) in toks.iter().enumerate().skip(open_idx) {
        if let AwkTok::Sym(s) = tok {
            if s == open_sym {
                depth += 1;
            } else if s == close_sym {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
        }
    }
    None
}

fn expand_awk_sub_repl(repl: &str, matched: &str) -> String {
    let mut out = String::with_capacity(repl.len());
    let mut chars = repl.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(&n) = chars.peek() {
                if n == '&' || n == '\\' {
                    out.push(n);
                    chars.next();
                    continue;
                }
            }
            out.push('\\');
        } else if c == '&' {
            out.push_str(matched);
        } else {
            out.push(c);
        }
    }
    out
}

fn strip_awk_newlines(toks: &[AwkTok]) -> Vec<AwkTok> {
    toks.iter()
        .filter(|t| !matches!(t, AwkTok::Newline))
        .cloned()
        .collect()
}

fn split_top_commas(toks: &[AwkTok]) -> Result<Vec<Vec<AwkTok>>, String> {
    if toks.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut paren = 0i32;
    let mut brack = 0i32;
    for tok in toks {
        if let AwkTok::Sym(s) = tok {
            match s.as_str() {
                "(" => paren += 1,
                ")" => {
                    paren -= 1;
                    if paren < 0 {
                        return Err("awk: unmatched ')'".into());
                    }
                }
                "[" => brack += 1,
                "]" => {
                    brack -= 1;
                    if brack < 0 {
                        return Err("awk: unmatched ']'".into());
                    }
                }
                "," if paren == 0 && brack == 0 => {
                    out.push(std::mem::take(&mut cur));
                    continue;
                }
                _ => {}
            }
        }
        cur.push(tok.clone());
    }
    if paren != 0 || brack != 0 {
        return Err("awk: unmatched delimiter".into());
    }
    out.push(cur);
    Ok(out)
}

fn split_top_semicolons(toks: &[AwkTok]) -> Result<Vec<Vec<AwkTok>>, String> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut paren = 0i32;
    let mut brack = 0i32;
    let mut brace = 0i32;
    for tok in toks {
        if let AwkTok::Sym(s) = tok {
            match s.as_str() {
                "(" => paren += 1,
                ")" => paren -= 1,
                "[" => brack += 1,
                "]" => brack -= 1,
                "{" => brace += 1,
                "}" => brace -= 1,
                ";" if paren == 0 && brack == 0 && brace == 0 => {
                    out.push(std::mem::take(&mut cur));
                    continue;
                }
                _ => {}
            }
        }
        cur.push(tok.clone());
    }
    if paren != 0 || brack != 0 || brace != 0 {
        return Err("awk: unmatched delimiter".into());
    }
    out.push(cur);
    Ok(out)
}

fn tokenize_awk(src: &str) -> Result<Vec<AwkTok>, String> {
    let mut toks = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut expect_regex = true;

    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap();
        if ch == '\n' {
            toks.push(AwkTok::Newline);
            i += 1;
            expect_regex = true;
            continue;
        }
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if ch == '#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if ch == '"' {
            i += 1;
            let start = i;
            let mut esc = false;
            let mut closed = false;
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                if esc {
                    esc = false;
                } else if c == '\\' {
                    esc = true;
                } else if c == '"' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err("awk: unterminated string literal".into());
            }
            let s = unescape_awk_string(&src[start..i - 1]);
            toks.push(AwkTok::Str(s));
            expect_regex = false;
            continue;
        }
        if ch == '/' && expect_regex {
            i += 1;
            let mut r = String::new();
            let mut closed = false;
            let mut class_state = RegexClassState::default();
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                i += c.len_utf8();
                if c == '/' && !class_state.in_class() {
                    closed = true;
                    break;
                } else if c == '\\' && i < bytes.len() {
                    let n = src[i..].chars().next().unwrap();
                    i += n.len_utf8();
                    if n != '/' || class_state.in_class() {
                        r.push('\\');
                    }
                    r.push(n);
                } else {
                    let next_c = src[i..].chars().next();
                    class_state.step(c, next_c);
                    r.push(c);
                }
            }
            if !closed {
                return Err("awk: unterminated regex literal".into());
            }
            toks.push(AwkTok::Regex(r));
            expect_regex = false;
            continue;
        }
        if ch == '$' {
            i += 1;
            toks.push(AwkTok::Sym("$".to_string()));
            expect_regex = true;
            continue;
        }
        if ch.is_ascii_digit() || (ch == '.' && bytes.get(i + 1).is_some_and(|b| b.is_ascii_digit())) {
            let start = i;
            let mut seen_dot = ch == '.';
            i += 1;
            while i < bytes.len() {
                if bytes[i].is_ascii_digit() {
                    i += 1;
                } else if bytes[i] == b'.' && !seen_dot {
                    seen_dot = true;
                    i += 1;
                } else {
                    break;
                }
            }
            if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
                i += 1;
                if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                    i += 1;
                }
                if i >= bytes.len() || !bytes[i].is_ascii_digit() {
                    return Err(format!("awk: invalid number literal '{}'", &src[start..i]));
                }
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let num_str = &src[start..i];
            let n: f64 = num_str
                .parse()
                .map_err(|_| format!("awk: invalid number literal '{num_str}'"))?;
            toks.push(AwkTok::Num(n));
            expect_regex = false;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let id = src[start..i].to_string();
            expect_regex = matches!(
                id.as_str(),
                "print" | "printf" | "return" | "in" | "else" | "do"
            );
            toks.push(AwkTok::Ident(id));
            continue;
        }

        let two = src.get(i..i + 2).unwrap_or("");
        if matches!(
            two,
            "==" | "!=" | "<=" | ">=" | "&&" | "||" | "++" | "--" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "!~"
        ) {
            toks.push(AwkTok::Sym(two.to_string()));
            i += 2;
            expect_regex = !matches!(two, "++" | "--");
            continue;
        }

        if matches!(
            ch,
            '+' | '-' | '*' | '/' | '%' | '^' | '~' | '<' | '>' | '!' | '=' | '?' | ':' | ',' | ';' | '(' | ')' | '[' | ']' | '{' | '}'
        ) {
            let sym = ch.to_string();
            i += ch.len_utf8();
            expect_regex = !matches!(sym.as_str(), ")" | "]");
            toks.push(AwkTok::Sym(sym));
        } else {
            return Err(format!("awk: unexpected character '{ch}'"));
        }
    }
    Ok(toks)
}

fn expr_to_lvalue(mut expr: AwkExpr) -> Result<AwkLValue, String> {
    match &mut expr {
        AwkExpr::Var(n) => Ok(AwkLValue::Var(std::mem::take(n))),
        AwkExpr::Field(e) => Ok(AwkLValue::Field(Box::new(std::mem::replace(
            e.as_mut(),
            AwkExpr::Num(0.0),
        )))),
        AwkExpr::Index { arr, keys } => Ok(AwkLValue::ArrElem {
            arr: std::mem::take(arr),
            keys: std::mem::take(keys),
        }),
        _ => Err("awk: invalid lvalue for assignment or increment".into()),
    }
}

struct AwkExprParser<'a> {
    toks: &'a [AwkTok],
    pos: usize,
}

impl<'a> AwkExprParser<'a> {
    fn peek(&self) -> Option<&AwkTok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<&AwkTok> {
        let t = self.toks.get(self.pos);
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn eat_sym(&mut self, s: &str) -> bool {
        if matches!(self.peek(), Some(AwkTok::Sym(sym)) if sym == s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_sym(&mut self, s: &str, msg: &str) -> Result<(), String> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            Err(msg.to_string())
        }
    }

    fn can_start_concat(&self) -> bool {
        match self.peek() {
            Some(AwkTok::Ident(id)) => !matches!(id.as_str(), "in" | "else"),
            Some(AwkTok::Str(_) | AwkTok::Num(_) | AwkTok::Regex(_)) => true,
            Some(AwkTok::Sym(s)) => matches!(s.as_str(), "$" | "(" | "!" | "++" | "--"),
            _ => false,
        }
    }

    fn check_height(height: usize) -> Result<usize, String> {
        if height > MAX_EVAL_DEPTH {
            Err("awk: expression nesting exceeds maximum depth".into())
        } else {
            Ok(height)
        }
    }

    #[inline(never)]
    fn parse_assign(
        &mut self,
        lhs: AwkExpr,
        lhs_h: usize,
        op: AwkAssignOp,
        depth: usize,
    ) -> Result<(AwkExpr, usize), String> {
        let target = expr_to_lvalue(lhs)?;
        let (rhs, rhs_h) = self.parse_expr(1, depth + 1)?;
        let h = Self::check_height(1 + lhs_h.max(rhs_h))?;
        Ok((
            AwkExpr::Assign {
                target,
                op,
                rhs: Box::new(rhs),
            },
            h,
        ))
    }

    #[inline(never)]
    fn parse_ternary(
        &mut self,
        lhs: AwkExpr,
        lhs_h: usize,
        depth: usize,
    ) -> Result<(AwkExpr, usize), String> {
        let (then_e, then_h) = self.parse_expr(0, depth + 1)?;
        self.expect_sym(":", "awk: expected ':' in ternary expression")?;
        let (else_e, else_h) = self.parse_expr(3, depth + 1)?;
        let h = Self::check_height(1 + lhs_h.max(then_h).max(else_h))?;
        Ok((
            AwkExpr::Ternary {
                cond: Box::new(lhs),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            },
            h,
        ))
    }

    #[inline(never)]
    fn parse_special_infix(
        &mut self,
        lhs: AwkExpr,
        lhs_h: usize,
        depth: usize,
    ) -> Result<(AwkExpr, usize), String> {
        let tok = self
            .peek()
            .ok_or_else(|| "awk: unexpected end of expression".to_string())?;
        match tok {
            AwkTok::Sym(s) => match s.as_str() {
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" => {
                    let op = match s.as_str() {
                        "=" => AwkAssignOp::Assign,
                        "+=" => AwkAssignOp::Add,
                        "-=" => AwkAssignOp::Sub,
                        "*=" => AwkAssignOp::Mul,
                        "/=" => AwkAssignOp::Div,
                        "%=" => AwkAssignOp::Mod,
                        _ => AwkAssignOp::Pow,
                    };
                    self.pos += 1;
                    self.parse_assign(lhs, lhs_h, op, depth)
                }
                "?" => {
                    self.pos += 1;
                    self.parse_ternary(lhs, lhs_h, depth)
                }
                other => Err(format!("awk: unexpected token '{other}'")),
            },
            AwkTok::Ident(id) if id == "in" => {
                self.pos += 1;
                let Some(AwkTok::Ident(arr)) = self.next().cloned() else {
                    return Err("awk: expected array name after 'in'".into());
                };
                let h = Self::check_height(1 + lhs_h)?;
                Ok((AwkExpr::In { keys: vec![lhs], arr }, h))
            }
            _ => Err("awk: unexpected token in expression".into()),
        }
    }

    fn parse_expr(&mut self, min_bp: u8, depth: usize) -> Result<(AwkExpr, usize), String> {
        if depth > MAX_EVAL_DEPTH {
            return Err("awk: expression nesting exceeds maximum depth".into());
        }
        let (mut lhs, mut lhs_h) = self.parse_prefix(depth)?;

        while let Some(tok) = self.peek() {
            let binop: Option<(u8, u8, AwkBinOp, bool)> = match tok {
                AwkTok::Sym(s) => match s.as_str() {
                    "||" => Some((5, 6, AwkBinOp::Or, true)),
                    "&&" => Some((7, 8, AwkBinOp::And, true)),
                    "~" => Some((11, 12, AwkBinOp::Match, true)),
                    "!~" => Some((11, 12, AwkBinOp::NotMatch, true)),
                    "<" => Some((13, 14, AwkBinOp::Lt, true)),
                    "<=" => Some((13, 14, AwkBinOp::Le, true)),
                    "==" => Some((13, 14, AwkBinOp::Eq, true)),
                    "!=" => Some((13, 14, AwkBinOp::Ne, true)),
                    ">=" => Some((13, 14, AwkBinOp::Ge, true)),
                    ">" => Some((13, 14, AwkBinOp::Gt, true)),
                    "+" => Some((17, 18, AwkBinOp::Add, true)),
                    "-" => Some((17, 18, AwkBinOp::Sub, true)),
                    "*" => Some((19, 20, AwkBinOp::Mul, true)),
                    "/" => Some((19, 20, AwkBinOp::Div, true)),
                    "%" => Some((19, 20, AwkBinOp::Mod, true)),
                    "^" => Some((23, 22, AwkBinOp::Pow, true)),
                    _ => None,
                },
                _ => None,
            }
            .or_else(|| {
                self.can_start_concat()
                    .then_some((15, 16, AwkBinOp::Concat, false))
            });
            if let Some((l_bp, r_bp, op, consume_tok)) = binop {
                if l_bp < min_bp {
                    break;
                }
                if consume_tok {
                    self.pos += 1;
                }
                let (rhs, rhs_h) = self.parse_expr(r_bp, depth + 1)?;
                lhs_h = Self::check_height(1 + lhs_h.max(rhs_h))?;
                lhs = AwkExpr::BinOp {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
                continue;
            }

            let special_bp: Option<u8> = match tok {
                AwkTok::Sym(s) => match s.as_str() {
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" => Some(2),
                    "?" => Some(4),
                    _ => None,
                },
                AwkTok::Ident(id) if id == "in" => Some(9),
                _ => None,
            };
            if let Some(l_bp) = special_bp {
                if l_bp < min_bp {
                    break;
                }
                let taken = std::mem::replace(&mut lhs, AwkExpr::Num(0.0));
                (lhs, lhs_h) = self.parse_special_infix(taken, lhs_h, depth)?;
                continue;
            }
            break;
        }

        Ok((lhs, lhs_h))
    }

    #[inline(never)]
    fn parse_unary(&mut self, op: AwkUnaryOp, depth: usize) -> Result<(AwkExpr, usize), String> {
        let (expr, h) = self.parse_expr(21, depth + 1)?;
        Ok((
            AwkExpr::Unary {
                op,
                expr: Box::new(expr),
            },
            Self::check_height(1 + h)?,
        ))
    }

    #[inline(never)]
    fn parse_pre_inc(&mut self, delta: f64, depth: usize) -> Result<(AwkExpr, usize), String> {
        let (operand, h) = self.parse_atom(false, depth + 1)?;
        let target = expr_to_lvalue(operand)?;
        Ok((AwkExpr::PreInc { target, delta }, Self::check_height(1 + h)?))
    }

    fn parse_prefix(&mut self, depth: usize) -> Result<(AwkExpr, usize), String> {
        if depth > MAX_EVAL_DEPTH {
            return Err("awk: expression nesting exceeds maximum depth".into());
        }
        let (expr, expr_h) = match self.peek() {
            Some(AwkTok::Sym(s)) if matches!(s.as_str(), "-" | "+" | "!") => {
                let op = match s.as_str() {
                    "-" => AwkUnaryOp::Neg,
                    "+" => AwkUnaryOp::Pos,
                    _ => AwkUnaryOp::Not,
                };
                self.pos += 1;
                return self.parse_unary(op, depth);
            }
            Some(AwkTok::Sym(s)) if matches!(s.as_str(), "++" | "--") => {
                let delta = if s == "++" { 1.0 } else { -1.0 };
                self.pos += 1;
                return self.parse_pre_inc(delta, depth);
            }
            Some(AwkTok::Sym(s)) if s == "(" => {
                self.pos += 1;
                self.parse_paren_expr(depth)?
            }
            Some(AwkTok::Ident(_)) => {
                let Some(AwkTok::Ident(name)) = self.next().cloned() else {
                    unreachable!()
                };
                self.parse_ident_atom(name, depth)?
            }
            _ => return self.parse_atom(true, depth),
        };
        if matches!(self.peek(), Some(AwkTok::Sym(s)) if s == "++" || s == "--") {
            self.parse_postfix_inc(expr, expr_h)
        } else {
            Ok((expr, expr_h))
        }
    }

    #[inline(never)]
    fn parse_paren_expr(&mut self, depth: usize) -> Result<(AwkExpr, usize), String> {
        if self.eat_sym(")") {
            return Err("awk: empty '()' in expression".into());
        }
        let (first, first_h) = self.parse_expr(0, depth + 1)?;
        if self.eat_sym(")") {
            return Ok((first, first_h));
        }
        self.parse_paren_tuple_in(first, first_h, depth)
    }

    #[inline(never)]
    fn parse_paren_tuple_in(
        &mut self,
        first: AwkExpr,
        first_h: usize,
        depth: usize,
    ) -> Result<(AwkExpr, usize), String> {
        let mut items = vec![first];
        let mut max_h = first_h;
        while self.eat_sym(",") {
            let (item, h) = self.parse_expr(0, depth + 1)?;
            max_h = max_h.max(h);
            items.push(item);
        }
        self.expect_sym(")", "awk: unmatched '('")?;
        if matches!(self.peek(), Some(AwkTok::Ident(id)) if id == "in") {
            self.pos += 1;
            let Some(AwkTok::Ident(arr)) = self.next().cloned() else {
                return Err("awk: expected array name after 'in'".into());
            };
            Ok((AwkExpr::In { keys: items, arr }, Self::check_height(1 + max_h)?))
        } else {
            Err("awk: unexpected ',' inside parentheses".into())
        }
    }

    #[inline(never)]
    fn parse_call_args(&mut self, name: String, depth: usize) -> Result<(AwkExpr, usize), String> {
        let mut args = Vec::new();
        let mut max_h = 0usize;
        if !self.eat_sym(")") {
            loop {
                let (arg, h) = self.parse_expr(0, depth + 1)?;
                max_h = max_h.max(h);
                args.push(arg);
                if self.eat_sym(",") {
                    continue;
                }
                self.expect_sym(")", &format!("awk: unmatched '(' in {name}(...)"))?;
                break;
            }
        }
        let h = if args.is_empty() {
            1
        } else {
            Self::check_height(1 + max_h)?
        };
        Ok((AwkExpr::Call { name, args }, h))
    }

    #[inline(never)]
    fn parse_subscript_keys(
        &mut self,
        name: String,
        depth: usize,
    ) -> Result<(AwkExpr, usize), String> {
        let mut keys = Vec::new();
        let mut max_h = 0usize;
        if self.eat_sym("]") {
            return Err(format!("awk: empty subscript in {name}[]"));
        }
        loop {
            let (k, h) = self.parse_expr(0, depth + 1)?;
            max_h = max_h.max(h);
            keys.push(k);
            if self.eat_sym(",") {
                continue;
            }
            self.expect_sym("]", &format!("awk: unmatched '[' in {name}[...]"))?;
            break;
        }
        Ok((AwkExpr::Index { arr: name, keys }, Self::check_height(1 + max_h)?))
    }

    #[inline(never)]
    fn parse_ident_atom(&mut self, name: String, depth: usize) -> Result<(AwkExpr, usize), String> {
        if matches!(name.as_str(), "in" | "else") {
            return Err(format!("awk: unexpected keyword '{name}'"));
        }
        if self.eat_sym("(") {
            self.parse_call_args(name, depth)
        } else if self.eat_sym("[") {
            self.parse_subscript_keys(name, depth)
        } else {
            Ok((AwkExpr::Var(name), 1))
        }
    }

    #[inline(never)]
    fn parse_other_atom(&mut self, depth: usize) -> Result<(AwkExpr, usize), String> {
        let tok = self
            .next()
            .cloned()
            .ok_or_else(|| "awk: unexpected end of expression".to_string())?;
        match tok {
            AwkTok::Num(n) => Ok((AwkExpr::Num(n), 1)),
            AwkTok::Str(s) => Ok((AwkExpr::Str(s), 1)),
            AwkTok::Regex(r) => Ok((AwkExpr::Regex(r), 1)),
            AwkTok::Sym(s) if s == "$" => {
                let (inner, h) = self.parse_atom(false, depth + 1)?;
                Ok((AwkExpr::Field(Box::new(inner)), Self::check_height(1 + h)?))
            }
            AwkTok::Ident(name) => self.parse_ident_atom(name, depth),
            AwkTok::Sym(s) => Err(format!("awk: unexpected token '{s}'")),
            AwkTok::Newline => Err("awk: unexpected newline in expression".into()),
        }
    }

    #[inline(never)]
    fn parse_postfix_inc(
        &mut self,
        mut expr: AwkExpr,
        mut expr_h: usize,
    ) -> Result<(AwkExpr, usize), String> {
        while let Some(AwkTok::Sym(s)) = self.peek() {
            if s == "++" || s == "--" {
                let delta = if s == "++" { 1.0 } else { -1.0 };
                self.pos += 1;
                let target = expr_to_lvalue(expr)?;
                expr_h = Self::check_height(1 + expr_h)?;
                expr = AwkExpr::PostInc { target, delta };
            } else {
                break;
            }
        }
        Ok((expr, expr_h))
    }

    fn parse_atom(&mut self, allow_postfix_inc: bool, depth: usize) -> Result<(AwkExpr, usize), String> {
        if depth > MAX_EVAL_DEPTH {
            return Err("awk: expression nesting exceeds maximum depth".into());
        }
        let (expr, expr_h) = if self.eat_sym("(") {
            self.parse_paren_expr(depth)?
        } else {
            self.parse_other_atom(depth)?
        };

        if allow_postfix_inc
            && matches!(self.peek(), Some(AwkTok::Sym(s)) if s == "++" || s == "--")
        {
            self.parse_postfix_inc(expr, expr_h)
        } else {
            Ok((expr, expr_h))
        }
    }
}

fn parse_awk_expr(toks: &[AwkTok]) -> Result<AwkExpr, String> {
    if toks.is_empty() {
        return Err("awk: empty expression".into());
    }
    let mut parser = AwkExprParser { toks, pos: 0 };
    let (expr, _height) = parser.parse_expr(0, 0)?;
    if parser.pos < parser.toks.len() {
        return Err("awk: unexpected trailing tokens in expression".into());
    }
    Ok(expr)
}

fn parse_awk_program(src: &str) -> Result<Vec<AwkRule>, String> {
    let toks = tokenize_awk(src)?;
    let mut rules = Vec::new();
    let mut i = 0;

    while i < toks.len() {
        while matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == ";")
            || matches!(toks.get(i), Some(AwkTok::Newline))
        {
            i += 1;
        }
        if i >= toks.len() {
            break;
        }
        if matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == "}") {
            return Err("awk: unmatched '}'".into());
        }

        let pat = if matches!(toks.get(i), Some(AwkTok::Ident(id)) if id == "BEGIN") {
            i += 1;
            while matches!(toks.get(i), Some(AwkTok::Newline)) {
                i += 1;
            }
            if !matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == "{") {
                return Err("awk: BEGIN requires an action block '{...}'".into());
            }
            AwkPat::Begin
        } else if matches!(toks.get(i), Some(AwkTok::Ident(id)) if id == "END") {
            i += 1;
            while matches!(toks.get(i), Some(AwkTok::Newline)) {
                i += 1;
            }
            if !matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == "{") {
                return Err("awk: END requires an action block '{...}'".into());
            }
            AwkPat::End
        } else if matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == "{") {
            AwkPat::Always
        } else {
            let mut pat_toks = Vec::new();
            let mut paren = 0i32;
            let mut brack = 0i32;
            while i < toks.len() {
                if paren == 0 && brack == 0 && matches!(&toks[i], AwkTok::Sym(s) if s == "{") {
                    break;
                }
                if paren == 0
                    && brack == 0
                    && (matches!(&toks[i], AwkTok::Sym(s) if s == ";")
                        || matches!(&toks[i], AwkTok::Newline))
                {
                    let cont = pat_toks
                        .last()
                        .is_some_and(|t| matches!(t, AwkTok::Sym(s) if s == ","));
                    if cont {
                        i += 1;
                        continue;
                    }
                    break;
                }
                if let AwkTok::Sym(s) = &toks[i] {
                    match s.as_str() {
                        "(" => paren += 1,
                        ")" => paren -= 1,
                        "[" => brack += 1,
                        "]" => brack -= 1,
                        _ => {}
                    }
                }
                if !matches!(&toks[i], AwkTok::Newline) {
                    pat_toks.push(toks[i].clone());
                }
                i += 1;
            }
            if paren != 0 || brack != 0 {
                return Err("awk: unmatched delimiter in pattern".into());
            }
            let parts = split_top_commas(&pat_toks)?;
            if parts.len() == 2 {
                if parts[0].is_empty() || parts[1].is_empty() {
                    return Err("awk: invalid range pattern".into());
                }
                let start_e = parse_awk_expr(&parts[0])?;
                let end_e = parse_awk_expr(&parts[1])?;
                AwkPat::Range(start_e, end_e)
            } else if parts.len() > 2 {
                return Err("awk: invalid range pattern with multiple commas".into());
            } else if pat_toks.len() == 1 {
                if let AwkTok::Regex(r) = &pat_toks[0] {
                    let rm = RegexMatcherBuilder::new()
                        .build(r)
                        .map_err(|e| format!("awk: invalid regex /{r}/: {e}"))?;
                    AwkPat::Regex(rm)
                } else {
                    AwkPat::Expr(parse_awk_expr(&pat_toks)?)
                }
            } else {
                AwkPat::Expr(parse_awk_expr(&pat_toks)?)
            }
        };

        if matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == "{") {
            let end = matching_close(&toks, i, "{", "}").ok_or("awk: unmatched '{'")?;
            let body = parse_awk_stmts(&toks[i + 1..end], 0)?;
            rules.push(AwkRule { pat, body });
            i = end + 1;
        } else {
            rules.push(AwkRule {
                pat,
                body: vec![AwkStmt::Print(Vec::new())],
            });
            if matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == ";")
                || matches!(toks.get(i), Some(AwkTok::Newline))
            {
                i += 1;
            }
        }
    }
    Ok(rules)
}

fn parse_awk_stmts(toks: &[AwkTok], depth: usize) -> Result<Vec<AwkStmt>, String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("awk: statement nesting exceeds maximum depth".into());
    }
    let mut stmts = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        while matches!(toks.get(i), Some(AwkTok::Sym(s)) if s == ";")
            || matches!(toks.get(i), Some(AwkTok::Newline))
        {
            i += 1;
        }
        if i >= toks.len() {
            break;
        }
        let (stmt, next_i) = parse_one_awk_stmt(toks, i, depth)?;
        stmts.push(stmt);
        i = next_i;
    }
    Ok(stmts)
}

fn parse_one_awk_stmt(toks: &[AwkTok], i: usize, depth: usize) -> Result<(AwkStmt, usize), String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("awk: statement nesting exceeds maximum depth".into());
    }
    if matches!(&toks[i], AwkTok::Ident(id) if id == "if") {
        if !matches!(toks.get(i + 1), Some(AwkTok::Sym(s)) if s == "(") {
            return Err("awk: expected '(' after if".into());
        }
        let c_end = matching_close(toks, i + 1, "(", ")").ok_or("awk: unmatched '(' in if")?;
        let cond = parse_awk_expr(&strip_awk_newlines(&toks[i + 2..c_end]))?;
        let (then_b, mut after) = parse_single_or_block(toks, c_end + 1, depth + 1)?;
        let mut lookahead = after;
        while matches!(toks.get(lookahead), Some(AwkTok::Sym(s)) if s == ";")
            || matches!(toks.get(lookahead), Some(AwkTok::Newline))
        {
            lookahead += 1;
        }
        let mut else_b = Vec::new();
        if matches!(toks.get(lookahead), Some(AwkTok::Ident(id)) if id == "else") {
            let (eb, e_after) = parse_single_or_block(toks, lookahead + 1, depth + 1)?;
            else_b = eb;
            after = e_after;
        }
        return Ok((AwkStmt::If { cond, then_b, else_b }, after));
    }

    if matches!(&toks[i], AwkTok::Ident(id) if id == "while") {
        if !matches!(toks.get(i + 1), Some(AwkTok::Sym(s)) if s == "(") {
            return Err("awk: expected '(' after while".into());
        }
        let c_end = matching_close(toks, i + 1, "(", ")").ok_or("awk: unmatched '(' in while")?;
        let cond = parse_awk_expr(&strip_awk_newlines(&toks[i + 2..c_end]))?;
        let (body, after) = parse_single_or_block(toks, c_end + 1, depth + 1)?;
        return Ok((AwkStmt::While { cond, body }, after));
    }

    if matches!(&toks[i], AwkTok::Ident(id) if id == "for") {
        if !matches!(toks.get(i + 1), Some(AwkTok::Sym(s)) if s == "(") {
            return Err("awk: expected '(' after for".into());
        }
        let c_end = matching_close(toks, i + 1, "(", ")").ok_or("awk: unmatched '(' in for")?;
        let header = strip_awk_newlines(&toks[i + 2..c_end]);
        let (body, after) = parse_single_or_block(toks, c_end + 1, depth + 1)?;
        if header.len() == 3 {
            if let (AwkTok::Ident(v), AwkTok::Ident(kw), AwkTok::Ident(arr)) =
                (&header[0], &header[1], &header[2])
            {
                if kw == "in" {
                    return Ok((
                        AwkStmt::ForIn {
                            var: v.clone(),
                            arr: arr.clone(),
                            body,
                        },
                        after,
                    ));
                }
            }
        }
        let parts = split_top_semicolons(&header)?;
        if parts.len() != 3 {
            return Err("awk: malformed for(...) header".into());
        }
        let init = if parts[0].is_empty() {
            None
        } else {
            Some(Box::new(parse_awk_simple(&parts[0])?))
        };
        let cond = if parts[1].is_empty() {
            None
        } else {
            Some(parse_awk_expr(&parts[1])?)
        };
        let step = if parts[2].is_empty() {
            None
        } else {
            Some(Box::new(parse_awk_simple(&parts[2])?))
        };
        return Ok((AwkStmt::ForC { init, cond, step, body }, after));
    }

    if matches!(&toks[i], AwkTok::Sym(s) if s == "{") {
        let end = matching_close(toks, i, "{", "}").ok_or("awk: unmatched '{'")?;
        let nested = parse_awk_stmts(&toks[i + 1..end], depth + 1)?;
        return Ok((
            AwkStmt::If {
                cond: AwkExpr::Num(1.0),
                then_b: nested,
                else_b: Vec::new(),
            },
            end + 1,
        ));
    }

    let mut end = i;
    let mut paren = 0i32;
    let mut brack = 0i32;
    while end < toks.len() {
        match &toks[end] {
            AwkTok::Sym(s) if s == "(" => paren += 1,
            AwkTok::Sym(s) if s == ")" => {
                paren -= 1;
                if paren < 0 {
                    return Err("awk: unmatched ')'".into());
                }
            }
            AwkTok::Sym(s) if s == "[" => brack += 1,
            AwkTok::Sym(s) if s == "]" => {
                brack -= 1;
                if brack < 0 {
                    return Err("awk: unmatched ']'".into());
                }
            }
            AwkTok::Sym(s) if (s == ";" || s == "}") && paren == 0 && brack == 0 => break,
            AwkTok::Newline if paren == 0 && brack == 0 => {
                let cont = end > i
                    && matches!(
                        toks.get(end - 1),
                        Some(AwkTok::Sym(s)) if matches!(s.as_str(), "," | "&&" | "||" | "?" | ":")
                    );
                if !cont {
                    break;
                }
            }
            _ => {}
        }
        end += 1;
    }
    if paren != 0 || brack != 0 {
        return Err("awk: unmatched delimiter in statement".into());
    }
    if end == i {
        return Err("awk: unexpected token in statement".into());
    }
    let clean_stmt_toks = strip_awk_newlines(&toks[i..end]);
    let stmt = if clean_stmt_toks.is_empty() {
        AwkStmt::Noop
    } else {
        parse_awk_simple(&clean_stmt_toks)?
    };
    let next_i = if matches!(toks.get(end), Some(AwkTok::Sym(s)) if s == ";")
        || matches!(toks.get(end), Some(AwkTok::Newline))
    {
        end + 1
    } else {
        end
    };
    Ok((stmt, next_i))
}

fn parse_single_or_block(
    toks: &[AwkTok],
    mut idx: usize,
    depth: usize,
) -> Result<(Vec<AwkStmt>, usize), String> {
    if depth > MAX_EVAL_DEPTH {
        return Err("awk: statement nesting exceeds maximum depth".into());
    }
    while matches!(toks.get(idx), Some(AwkTok::Newline)) {
        idx += 1;
    }
    if matches!(toks.get(idx), Some(AwkTok::Sym(s)) if s == "{") {
        let end = matching_close(toks, idx, "{", "}").ok_or("awk: unmatched '{'")?;
        Ok((parse_awk_stmts(&toks[idx + 1..end], depth + 1)?, end + 1))
    } else if idx < toks.len() {
        let (stmt, next_i) = parse_one_awk_stmt(toks, idx, depth + 1)?;
        Ok((vec![stmt], next_i))
    } else {
        Err("awk: expected statement or block".into())
    }
}

fn parse_awk_simple(toks: &[AwkTok]) -> Result<AwkStmt, String> {
    if toks.is_empty() {
        return Ok(AwkStmt::Noop);
    }
    match &toks[0] {
        AwkTok::Ident(id) if id == "break" => {
            if toks.len() > 1 {
                return Err("awk: unexpected tokens after break".into());
            }
            Ok(AwkStmt::Break)
        }
        AwkTok::Ident(id) if id == "continue" => {
            if toks.len() > 1 {
                return Err("awk: unexpected tokens after continue".into());
            }
            Ok(AwkStmt::Continue)
        }
        AwkTok::Ident(id) if id == "next" => {
            if toks.len() > 1 {
                return Err("awk: unexpected tokens after next".into());
            }
            Ok(AwkStmt::Next)
        }
        AwkTok::Ident(id) if id == "delete" => {
            let Some(AwkTok::Ident(arr)) = toks.get(1) else {
                return Err("awk: delete requires an array or element".into());
            };
            let keys_opt = if matches!(toks.get(2), Some(AwkTok::Sym(s)) if s == "[") {
                let end = matching_close(toks, 2, "[", "]").ok_or("awk: unmatched '[' in delete")?;
                if end + 1 != toks.len() {
                    return Err("awk: unexpected tokens after delete target".into());
                }
                let key_groups = split_top_commas(&toks[3..end])?;
                if key_groups.is_empty() || key_groups.iter().any(|g| g.is_empty()) {
                    return Err("awk: empty subscript in delete".into());
                }
                let mut key_exprs = Vec::with_capacity(key_groups.len());
                for g in key_groups {
                    key_exprs.push(parse_awk_expr(&g)?);
                }
                Some(key_exprs)
            } else {
                if toks.len() > 2 {
                    return Err("awk: unexpected tokens after delete array".into());
                }
                None
            };
            Ok(AwkStmt::Delete {
                arr: arr.clone(),
                keys: keys_opt,
            })
        }
        AwkTok::Ident(id) if id == "exit" => {
            let expr = if toks.len() > 1 {
                Some(parse_awk_expr(&toks[1..])?)
            } else {
                None
            };
            Ok(AwkStmt::Exit(expr))
        }
        AwkTok::Ident(id) if id == "print" => {
            let arg_toks = &toks[1..];
            if arg_toks.is_empty() {
                return Ok(AwkStmt::Print(Vec::new()));
            }
            let inner = if matches!(arg_toks.first(), Some(AwkTok::Sym(s)) if s == "(")
                && matching_close(arg_toks, 0, "(", ")") == Some(arg_toks.len() - 1)
            {
                &arg_toks[1..arg_toks.len() - 1]
            } else {
                arg_toks
            };
            if inner.is_empty() {
                return Ok(AwkStmt::Print(Vec::new()));
            }
            let groups = split_top_commas(inner)?;
            let mut exprs = Vec::with_capacity(groups.len());
            for g in groups {
                exprs.push(parse_awk_expr(&g)?);
            }
            Ok(AwkStmt::Print(exprs))
        }
        AwkTok::Ident(id) if id == "printf" => {
            let arg_toks = &toks[1..];
            let trimmed = if matches!(arg_toks.first(), Some(AwkTok::Sym(s)) if s == "(")
                && matching_close(arg_toks, 0, "(", ")") == Some(arg_toks.len() - 1)
            {
                &arg_toks[1..arg_toks.len() - 1]
            } else {
                arg_toks
            };
            if trimmed.is_empty() {
                return Err("awk: printf requires a format string".into());
            }
            let groups = split_top_commas(trimmed)?;
            let mut exprs = Vec::with_capacity(groups.len());
            for g in groups {
                exprs.push(parse_awk_expr(&g)?);
            }
            Ok(AwkStmt::Printf(exprs))
        }
        _ => Ok(AwkStmt::ExprStmt(parse_awk_expr(toks)?)),
    }
}

pub(crate) const AWK_SPECS: &[FlagSpec] = &[
    FlagSpec::str("field_sep", Some('F'), Some("field-separator")),
    FlagSpec::str("var", Some('v'), Some("assign")),
    FlagSpec::str("progfile", Some('f'), Some("file")),
    FlagSpec::flag("help", Some('h'), Some("help")),
];

pub(crate) fn run_awk_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse(
        "awk",
        AWK_SPECS,
        args,
        ParseOptions {
            stop_at_first_positional: true,
            ..Default::default()
        },
    ) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 2;
        }
    };
    if parsed.has("help") {
        let usage = PosixArgParser::format_usage(
            "awk",
            "[OPTIONS] 'PROGRAM' [FILE...]\n       awk [OPTIONS] -f PROGFILE [FILE...]",
            "Pattern scanning and text processing language.",
            AWK_SPECS,
        );
        pipe_bytes(stdout, stderr, usage.as_bytes(), b"");
        return 0;
    }

    let mut vm = AwkVm {
        fs: " ".to_string(),
        ofs: " ".to_string(),
        stats: Some(ctx.stats.clone()),
        ..Default::default()
    };

    if let Some(sep) = parsed.last_str("field_sep") {
        let unesc = unescape_awk_string(sep);
        vm.fs = unesc.clone();
        vm.vars.insert("FS".to_string(), AwkVal::Str(unesc));
    }
    for v in parsed.strs("var") {
        let Some((k, raw_val)) = v.split_once('=') else {
            let _ = stderr.write_line(&format!("awk: invalid -v assignment '{v}' (expected var=value)"));
            return 2;
        };
        if k.is_empty() {
            let _ = stderr.write_line(&format!("awk: invalid -v assignment '{v}' (empty variable name)"));
            return 2;
        }
        let unesc = unescape_awk_string(raw_val);
        vm.set_var(k.to_string(), AwkVal::from_input(unesc));
    }

    let progfiles: Vec<String> = parsed.strs("progfile").into_iter().map(str::to_string).collect();
    let pos = parsed.into_positionals();
    let (prog_src, files): (String, Vec<String>) = if !progfiles.is_empty() {
        let mut combined = String::new();
        for pf in progfiles {
            let bytes = if crate::shell::fence::is_null_device(&pf) {
                Arc::new(Vec::new())
            } else {
                let full = match ctx.resolve_path(cwd, &pf, PathAccess::Read) {
                    Ok(p) => p,
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        return 1;
                    }
                };
                match workspace_cache::global().read_file_verified(&full) {
                    Ok(b) => b,
                    Err(e) => {
                        let _ = stderr.write_line(&format!("awk: {pf}: {e}"));
                        return 2;
                    }
                }
            };
            let dec_pf =
                crate::encoding::decode_bytes_smart(&bytes, ctx.fallback_preference(), true);
            ctx.record_lossy_replacements(dec_pf.invalid_sequences);
            let clean = dec_pf.text.strip_prefix('\u{feff}').unwrap_or(&dec_pf.text);
            if !combined.is_empty() {
                combined.push('\n');
            }
            combined.push_str(clean);
        }
        (combined, pos)
    } else {
        let Some(first) = pos.first() else {
            let _ = stderr.write_line("awk: missing program");
            return 2;
        };
        (first.clone(), pos[1..].to_vec())
    };

    let rules = match parse_awk_program(&prog_src) {
        Ok(r) => r,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 2;
        }
    };

    for r in &rules {
        if vm.exit_code.is_some() || vm.aborted() {
            break;
        }
        if matches!(r.pat, AwkPat::Begin) {
            if let Err(e) = vm.exec_block(&r.body, 0) {
                let _ = stderr.write_line(&e);
                return 2;
            }
        }
    }

    let mut range_active = vec![false; rules.len()];
    let has_non_begin = rules.iter().any(|r| !matches!(r.pat, AwkPat::Begin));
    if vm.exit_code.is_none() && !vm.aborted() && has_non_begin {
        let targets = if files.is_empty() { vec!["-".to_string()] } else { files };
        for f in targets {
            if vm.exit_code.is_some() || vm.aborted() {
                break;
            }
            let data_arc: Arc<Vec<u8>> = if f == "-" {
                let mut raw = Vec::new();
                if let Err(e) = stdin.clone().pipe_to(&mut raw) {
                    let _ = stderr.write_line(&format!("awk: {f}: {e}"));
                    return 2;
                }
                Arc::new(raw)
            } else if crate::shell::fence::is_null_device(&f) {
                Arc::new(Vec::new())
            } else {
                let full = match ctx.resolve_path(cwd, &f, PathAccess::Read) {
                    Ok(p) => p,
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        return 1;
                    }
                };
                match workspace_cache::global().read_file_verified(&full) {
                    Ok(b) => b,
                    Err(e) => {
                        let _ = stderr.write_line(&format!("awk: {f}: {e}"));
                        return 2;
                    }
                }
            };
            let dec_in =
                crate::encoding::decode_bytes_smart(&data_arc, ctx.fallback_preference(), true);
            ctx.record_lossy_replacements(dec_in.invalid_sequences);
            let text = dec_in.text;
            vm.fnr = 0;
            vm.pinned &= !awk_pin("FNR");
            for raw_line in text.lines() {
                if vm.exit_code.is_some() || vm.aborted() {
                    break;
                }
                let line = raw_line.trim_end_matches('\r');
                vm.nr = vm.nr.saturating_add(1);
                vm.fnr = vm.fnr.saturating_add(1);
                vm.pinned &= !(awk_pin("NR") | awk_pin("FNR"));
                vm.next_flag = false;
                vm.split_fields(line);

                for (rule_idx, r) in rules.iter().enumerate() {
                    if vm.next_flag || vm.exit_code.is_some() || vm.aborted() {
                        break;
                    }
                    let matched = match &r.pat {
                        AwkPat::Always => true,
                        AwkPat::Begin | AwkPat::End => false,
                        AwkPat::Regex(rm) => rm.is_match(line.as_bytes()).unwrap_or(false),
                        AwkPat::Expr(expr) => match vm.eval_expr(expr, 0) {
                            Ok(v) => v.is_truthy(),
                            Err(e) => {
                                let _ = stderr.write_line(&e);
                                return 2;
                            }
                        },
                        AwkPat::Range(start_e, end_e) => {
                            if !range_active[rule_idx] {
                                let s = match vm.eval_expr(start_e, 0) {
                                    Ok(v) => v.is_truthy(),
                                    Err(e) => {
                                        let _ = stderr.write_line(&e);
                                        return 2;
                                    }
                                };
                                if s {
                                    let e = match vm.eval_expr(end_e, 0) {
                                        Ok(v) => v.is_truthy(),
                                        Err(e) => {
                                            let _ = stderr.write_line(&e);
                                            return 2;
                                        }
                                    };
                                    range_active[rule_idx] = !e;
                                    true
                                } else {
                                    false
                                }
                            } else {
                                let e = match vm.eval_expr(end_e, 0) {
                                    Ok(v) => v.is_truthy(),
                                    Err(e) => {
                                        let _ = stderr.write_line(&e);
                                        return 2;
                                    }
                                };
                                if e {
                                    range_active[rule_idx] = false;
                                }
                                true
                            }
                        }
                    };
                    if matched {
                        if let Err(e) = vm.exec_block(&r.body, 0) {
                            let _ = stderr.write_line(&e);
                            return 2;
                        }
                    }
                }
            }
        }
    }

    let pending_exit = vm.exit_code.take();
    if !vm.aborted() {
        for r in &rules {
            if vm.exit_code.is_some() || vm.aborted() {
                break;
            }
            if matches!(r.pat, AwkPat::End) {
                if let Err(e) = vm.exec_block(&r.body, 0) {
                    let _ = stderr.write_line(&e);
                    return 2;
                }
            }
        }
    }

    pipe_bytes(stdout, stderr, vm.out.as_bytes(), b"");
    if vm.aborted() {
        124
    } else {
        vm.exit_code.or(pending_exit).unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn printf_formatting_reuse_and_no_arg_unescaping() {
        let out = format_printf(
            "%-5s %03d %x\\n",
            &["hi".into(), "7".into(), "255".into()],
        );
        assert_eq!(out, "hi    007 ff\n");

        let reused = format_printf("%s,", &["a".into(), "b".into(), "c".into()]);
        assert_eq!(reused, "a,b,c,");

        // In awk printf (unescape_fmt = false, repeat_fmt = false), %s values must never be escape-decoded.
        let awk_out = format_printf_inner("%s\n", &[r"a\nb".into()], false, false);
        assert_eq!(awk_out, "a\\nb\n");

        // awk printf must NOT repeat format string across extra args (Issue #19)
        let awk_no_repeat =
            format_printf_inner("%s,", &["a".into(), "b".into(), "c".into()], false, false);
        assert_eq!(awk_no_repeat, "a,");
    }

    #[test]
    fn printf_and_awk_byte_escapes_forming_utf8_emit_the_character() {
        // POSIX `\ddd` and bash `\xHH` write bytes, so a run of escapes that spells a UTF-8
        // sequence must print that character, not one Latin-1 char per byte.
        let out = format_printf(r"\303\251|\xc3\xa9|\xC3\xA9|\303\xa9|\xe2\x9c\x93|\xf0\x9f\x98\x80\n", &[]);
        assert_eq!(out, "é|é|é|é|✓|😀\n");

        let b_arg = format_printf("%b|%b", &[r"\0303\0251".into(), r"\xe2\x82\xac".into()]);
        assert_eq!(b_arg, "é|€");

        // Bytes that do not form a valid sequence keep the one-char-per-byte fallback without
        // swallowing a valid sequence that follows, and octal values mask to one byte (& 0xFF).
        let edge = format_printf(r"\xc3A|\xe9|\x41|\xc3\xc3\xa9|\xc0\x80|\xed\xa0\x80|\777\n", &[]);
        assert_eq!(edge, "\u{c3}A|\u{e9}|A|\u{c3}é|\u{c0}\u{80}|\u{ed}\u{a0}\u{80}|\u{ff}\n");

        // Sibling `awk` string literal escapes share the same UTF-8 byte-run decoder.
        assert_eq!(
            unescape_awk_string(r"\303\251|\xe2\x9c\x93|\xf0\x9f\x98\x80|\xc3A|\xz"),
            "é|✓|😀|\u{c3}A|xz"
        );
    }

    #[test]
    fn fold_wraps_spaces_and_multibyte_utf8() {
        let mut out = String::new();
        wrap_fold_line("hello world again", 10, true, false, &mut out);
        assert_eq!(out, "hello \nworld \nagain\n");

        let mut utf = String::new();
        wrap_fold_line("αβγδεζ", 3, false, false, &mut utf);
        assert_eq!(utf, "αβγ\nδεζ\n");
    }

    #[tokio::test]
    async fn printf_handles_over_1024_reuse_passes_and_awk_fs_split_regex() {
        let many: Vec<String> = (1..=1500).map(|i| i.to_string()).collect();
        let out = format_printf("%s\n", &many);
        assert_eq!(out.lines().count(), 1500);
        assert!(out.ends_with("1500\n"));

        let res = crate::shell::run_command(
            r#"printf '%s\n' 'a:b12c:d' | awk -v FS=: -v OFS='|' '{ n = split($2, arr, /[0-9]+/); print $1, arr[1], arr[2], n }'"#,
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
        assert_eq!(res.stdout.trim(), "a|b|c|2");

        let pinned_res = crate::shell::run_command("awk -v NR=5 'BEGIN { print NR }'", None, None)
            .await
            .unwrap();
        assert_eq!(pinned_res.exit_code, 0, "stderr: {}", pinned_res.stderr);
        assert_eq!(pinned_res.stdout, "5\n");
    }

    #[tokio::test]
    async fn printf_awk_and_nl_width_and_precision_are_capped() {
        let p_w = format_printf("%999999999s", &["x".into()]);
        assert_eq!(p_w.len(), MAX_FMT_WIDTH);
        assert!(p_w.ends_with('x'));

        let p_p = format_printf("%.999999999f", &["1.5".into()]);
        assert!(p_p.len() <= MAX_FMT_WIDTH + 16);
        assert!(p_p.starts_with("1.500"));

        let awk_p = crate::shell::run_command(
            "awk 'BEGIN { printf \"%999999999s\", \"ok\" }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_p.exit_code, 0, "stderr: {}", awk_p.stderr);
        assert_eq!(awk_p.stdout.len(), MAX_FMT_WIDTH);
        assert!(awk_p.stdout.ends_with("ok"));

        let nl_w = crate::shell::run_command("printf 'hello\\n' | nl -w 999999999", None, None)
            .await
            .unwrap();
        assert_eq!(nl_w.exit_code, 0, "stderr: {}", nl_w.stderr);
        assert!(nl_w.stdout.len() <= MAX_FMT_WIDTH + 32);
        assert!(nl_w.stdout.contains("1\thello"));
    }

    #[test]
    fn dirname_handles_root_and_drive_root_cleanly() {
        let ctx = ExecCtx {
            stats: Arc::new(ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        let cwd = Path::new(".");
        for (input, expected) in [
            ("/", "/\n"),
            ("///", "/\n"),
            ("C:/", "C:/\n"),
            (r"C:\", "C:/\n"),
            ("C:", "C:/\n"),
            ("foo", ".\n"),
            ("a/b", "a\n"),
        ] {
            let (code, out, err) =
                run_path_util_sync(PathUtilKind::Dirname, &[input.into()], cwd, &ctx);
            assert_eq!(code, 0, "input={input} err={err}");
            assert_eq!(out, expected, "input={input}");
        }
    }

    #[tokio::test]
    async fn awk_pratt_parser_unified_val_and_fail_closed_regressions() {
        // 1. !seen[$0]++ deduplication (both as pattern and inside block)
        let dedup = crate::shell::run_command(
            "printf 'a\\nb\\na\\nc\\nb\\n' | awk '!seen[$0]++'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(dedup.exit_code, 0, "stderr: {}", dedup.stderr);
        assert_eq!(dedup.stdout.replace("\r\n", "\n"), "a\nb\nc\n");

        // 2. `$1 in a` membership without auto-vivification
        let mem = crate::shell::run_command(
            "printf 'k1\\nk2\\nk3\\n' | awk 'BEGIN { a[\"k1\"]=1; a[\"k3\"]=1 } $1 in a { print $1 } END { print length(a) }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(mem.exit_code, 0, "stderr: {}", mem.stderr);
        assert_eq!(mem.stdout.replace("\r\n", "\n"), "k1\nk3\n2\n");

        // 3. Concatenation vs arithmetic precedence: `"v=" $1 + 1`
        let prec = crate::shell::run_command(
            "printf '5\\n' | awk '{ print \"v=\" $1 + 1 }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(prec.exit_code, 0, "stderr: {}", prec.stderr);
        assert_eq!(prec.stdout.trim(), "v=6");

        // 4. `print($1,$2)` parenthesized multi-arg print + `-v OFS='\t'` escape handling
        let print_paren = crate::shell::run_command(
            "printf 'alpha beta\\n' | awk -v OFS='\\t' '{ print($1,$2) }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(print_paren.exit_code, 0, "stderr: {}", print_paren.stderr);
        assert_eq!(print_paren.stdout, "alpha\tbeta\n");

        // 5. `/START/,/END/` range pattern (including multiple ranges)
        let range = crate::shell::run_command(
            "printf 'skip\\nSTART\\nin1\\nin2\\nEND\\nmid\\nSTART\\nEND\\nafter\\n' | awk '/START/,/END/'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(range.exit_code, 0, "stderr: {}", range.stderr);
        assert_eq!(
            range.stdout.replace("\r\n", "\n"),
            "START\nin1\nin2\nEND\nSTART\nEND\n"
        );

        // 6. `length(arr)` after split / insert / delete
        let arr_len = crate::shell::run_command(
            "awk 'BEGIN { n = split(\"x:y:z\", a, \":\"); delete a[2]; print n, length(a) }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(arr_len.exit_code, 0, "stderr: {}", arr_len.stderr);
        assert_eq!(arr_len.stdout.trim(), "3 2");

        // 7. Numeric vs string comparison semantics (`$1 > 5` on "20" vs "5")
        let cmp_res = crate::shell::run_command(
            "printf '20\\n4\\n' | awk '$1 > 5 { print $1 }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(cmp_res.exit_code, 0, "stderr: {}", cmp_res.stderr);
        assert_eq!(cmp_res.stdout.trim(), "20");

        // 8. Fail-closed syntax errors and depth overflow MUST return exit 2 (never silent "" + exit 0)
        let deep_awk = format!("awk 'BEGIN {{ print {}1{} }}'", "(".repeat(200), ")".repeat(200));
        for bad_cmd in [
            "awk '1 +'",
            "awk '{ 1 + }'",
            "awk 'BEGIN { print (1 }'",
            "awk 'BEGIN { \"unterminated }'",
            "awk 'BEGIN { /unterminated }'",
            "awk 'BEGIN { nope_fn(1) }'",
            "awk -v bad_no_eq '{print}'",
            deep_awk.as_str(),
        ] {
            let r = crate::shell::run_command(bad_cmd, None, None).await.unwrap();
            assert_eq!(r.exit_code, 2, "expected exit 2 for `{bad_cmd}`, got out=`{}` err=`{}`", r.stdout, r.stderr);
        }
    }

    #[tokio::test]
    async fn posix_flags_and_64bit_printf_edge_cases() {
        let base = std::env::temp_dir().join(format!("fastsh_t2_flags_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(base.join("a.txt"), "one\n").unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        // cut -sf1 and cut -b1-5
        let cut_sf = crate::shell::run_command("printf 'a:b\\nnodelim\\nc:d\\n' | cut -d: -sf1", None, None)
            .await
            .unwrap();
        assert_eq!(cut_sf.exit_code, 0, "stderr: {}", cut_sf.stderr);
        assert_eq!(cut_sf.stdout.replace("\r\n", "\n"), "a\nc\n");

        let cut_b = crate::shell::run_command("printf 'abcdefg\\n' | cut -b1-5", None, None)
            .await
            .unwrap();
        assert_eq!(cut_b.exit_code, 0, "stderr: {}", cut_b.stderr);
        assert_eq!(cut_b.stdout.trim(), "abcde");

        // tee -ai cluster
        let tee_ai = crate::shell::run_command(
            "printf 'two\\n' | tee -ai a.txt",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(tee_ai.exit_code, 0, "stderr: {}", tee_ai.stderr);
        assert_eq!(fs::read_to_string(base.join("a.txt")).unwrap(), "one\ntwo\n");

        // xargs -0r and --max-procs=
        let xargs_0r_empty = crate::shell::run_command("printf '' | xargs -0r echo nope", None, None)
            .await
            .unwrap();
        assert_eq!(xargs_0r_empty.exit_code, 0);
        assert!(xargs_0r_empty.stdout.is_empty());

        let xargs_0r_data = crate::shell::run_command(
            "printf 'x\\0y\\0' | xargs -0r --max-procs=2 -n1 echo",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(xargs_0r_data.exit_code, 0, "stderr: {}", xargs_0r_data.stderr);
        assert_eq!(xargs_0r_data.stdout.replace("\r\n", "\n"), "x\ny\n");

        // du --summarize --human-readable
        let du_sum = crate::shell::run_command("du --summarize --human-readable .", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(du_sum.exit_code, 0, "stderr: {}", du_sum.stderr);
        assert!(du_sum.stdout.contains(".\n"));

        // printf preserves negative numeric args & 64-bit ints & %#x
        let p_neg = crate::shell::run_command("printf '%d' -5", None, None).await.unwrap();
        assert_eq!(p_neg.exit_code, 0);
        assert_eq!(p_neg.stdout, "-5");

        let p_64 = crate::shell::run_command("printf '%d %#x' 9007199254740993 255", None, None)
            .await
            .unwrap();
        assert_eq!(p_64.exit_code, 0);
        assert_eq!(p_64.stdout, "9007199254740993 0xff");

        // Invalid bounded integer flags fail closed
        for bad in [
            "printf 'x\\n' | xargs --max-procs=-1 echo",
            "printf 'x\\n' | xargs --max-procs=abc echo",
            "printf 'x\\n' | xargs -n 0 echo",
            "printf 'x\\n' | nl -w 0",
            "printf 'x\\n' | nl -w -3",
            "printf 'x\\n' | fold -w 0",
            "printf 'x\\n' | fold -w abc",
            "du -d -1 .",
        ] {
            let r = crate::shell::run_command(bad, Some(&cwd_str), None).await.unwrap();
            assert_ne!(r.exit_code, 0, "expected failure for `{bad}`");
        }

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn wave3_track2_awk_printf_progfile_and_coreutils_polish() {
        let base = std::env::temp_dir().join(format!("fastsh_w3_t2_text_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let repo = base.join("repo");
        let outside = base.join("outside");
        fs::create_dir_all(repo.join("sub")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        let repo_str = repo.to_string_lossy().into_owned();

        // 1. [Issue #19] awk POSIX printf (no repeat) + sprintf (no repeat)
        let awk_printf = crate::shell::run_command(
            r#"awk 'BEGIN{printf "%s,", "a","b","c"}'"#,
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_printf.exit_code, 0, "stderr: {}", awk_printf.stderr);
        assert_eq!(awk_printf.stdout, "a,");

        let awk_sprintf = crate::shell::run_command(
            r#"awk 'BEGIN{print sprintf("%s,", "a","b","c")}'"#,
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_sprintf.exit_code, 0, "stderr: {}", awk_sprintf.stderr);
        assert_eq!(awk_sprintf.stdout, "a,\n");

        // 2. [Issue #19] awk -f <progfile> + --root fence
        fs::write(repo.join("prog.awk"), "BEGIN { sum = 0 }\n{ sum += $1 }\nEND { printf \"%d\\n\", sum }\n").unwrap();
        fs::write(repo.join("nums.txt"), "10\n20\n12\n").unwrap();
        fs::write(outside.join("bad.awk"), "BEGIN { print \"escaped\" }\n").unwrap();

        let awk_f = crate::shell::run_command_with_root(
            "awk -f prog.awk nums.txt",
            Some(&repo_str),
            None,
            Some(&repo),
        )
        .await
        .unwrap();
        assert_eq!(awk_f.exit_code, 0, "stderr: {}", awk_f.stderr);
        assert_eq!(awk_f.stdout, "42\n");

        let awk_f_blocked = crate::shell::run_command_with_root(
            "awk -f ../outside/bad.awk nums.txt",
            Some(&repo_str),
            None,
            Some(&repo),
        )
        .await
        .unwrap();
        assert_ne!(awk_f_blocked.exit_code, 0);
        assert!(awk_f_blocked.stderr.contains("--root"));

        // 3. printf 64-bit, -0xff, %#x, %b, \xHH, \uHHHH, \c
        let pf_res = crate::shell::run_command(
            r#"printf '%d %d %#x %b \x41\u0042 %s\n' 9007199254740993 -0xff 255 'a\tb\012c\x43\u0044' '\x41'"#,
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(pf_res.exit_code, 0, "stderr: {}", pf_res.stderr);
        assert_eq!(pf_res.stdout, "9007199254740993 -255 0xff a\tb\ncCD AB \\x41\n");

        let pf_stop = format_printf("%b-%s", &[r"hi\cignored".into(), "never".into()]);
        assert_eq!(pf_stop, "hi");

        // 4. tr: 3-digit octals, full POSIX [:class:], binary/CP932 byte preservation
        let tr_oct = crate::shell::run_command("printf 'a b\\n' | tr ' ' '\\012'", None, None)
            .await
            .unwrap();
        assert_eq!(tr_oct.exit_code, 0, "stderr: {}", tr_oct.stderr);
        assert_eq!(tr_oct.stdout.replace("\r\n", "\n"), "a\nb\n");

        let tr_classes = crate::shell::run_command(
            "printf 'Ab1! \\t\\n' | tr -d '[:punct:][:blank:]' | tr '[:lower:]' '[:upper:]'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(tr_classes.exit_code, 0, "stderr: {}", tr_classes.stderr);
        assert_eq!(tr_classes.stdout.replace("\r\n", "\n"), "AB1\n");

        let tr_xdigit = crate::shell::run_command(
            "printf '09afAFZ!' | tr -cd '[:xdigit:]'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(tr_xdigit.exit_code, 0);
        assert_eq!(tr_xdigit.stdout, "09afAF");

        // Binary / CP932 byte-safety in `tr` (non-UTF-8 bytes [0x8a, 0xbf] preserved verbatim)
        let ctx_plain = ExecCtx {
            stats: Arc::new(ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        let (tr_r, tr_w) = deno_task_shell::pipe();
        let (out_r, mut out_w) = deno_task_shell::pipe();
        let (err_r, mut err_w) = deno_task_shell::pipe();
        let mut writer = tr_w;
        writer.write_all(&[0x8a, 0xbf, b'a', b'b', 0xff]).unwrap();
        drop(writer);
        let tr_code = run_tr_sync(&["a".into(), "A".into()], tr_r, &mut out_w, &mut err_w);
        drop(out_w);
        drop(err_w);
        let mut tr_out = Vec::new();
        out_r.pipe_to(&mut tr_out).unwrap();
        let mut tr_err = Vec::new();
        err_r.pipe_to(&mut tr_err).unwrap();
        assert_eq!(tr_code, 0);
        assert_eq!(tr_out, vec![0x8a, 0xbf, b'A', b'b', 0xff]);
        assert!(tr_err.is_empty());

        // 5. cut: true -b byte slicing (non-UTF-8 safe) & error on -f 0 / inverted range -f 5-2
        let bin_file = repo.join("raw.bin");
        fs::write(&bin_file, [0x8a, 0xbf, b'X', b'Y', b'\n']).unwrap();
        let (cut_out_r, mut cut_out_w) = deno_task_shell::pipe();
        let (_cut_err_r, mut cut_err_w) = deno_task_shell::pipe();
        let (_empty_in_r, empty_in_w) = deno_task_shell::pipe();
        drop(empty_in_w);
        let cut_code = run_cut_sync(
            &["-b1-3".into(), "raw.bin".into()],
            &repo,
            &ctx_plain,
            _empty_in_r,
            &mut cut_out_w,
            &mut cut_err_w,
        );
        drop(cut_out_w);
        drop(cut_err_w);
        let mut cut_bytes = Vec::new();
        cut_out_r.pipe_to(&mut cut_bytes).unwrap();
        assert_eq!(cut_code, 0);
        assert_eq!(cut_bytes, vec![0x8a, 0xbf, b'X', b'\n']);

        for bad_cut in [
            "printf 'a:b\\n' | cut -d: -f 0",
            "printf 'a:b\\n' | cut -d: -f 0-2",
            "printf 'a:b\\n' | cut -d: -f 5-2",
            "printf 'abcdef\\n' | cut -b 5-2",
            "printf 'abcdef\\n' | cut -b 0",
        ] {
            let r = crate::shell::run_command(bad_cut, None, None).await.unwrap();
            assert_ne!(r.exit_code, 0, "expected cut error for `{bad_cut}`");
        }

        // 6. stat: -c/--format and 1-line no-newline --lines
        fs::write(repo.join("one_no_nl.txt"), "hello").unwrap();
        fs::write(repo.join("empty.txt"), "").unwrap();
        fs::write(repo.join("two_no_nl.txt"), "a\nb").unwrap();

        let (sc1, sout1, serr1) = run_stat_sync(&["-l".into(), "one_no_nl.txt".into()], &repo, &ctx_plain);
        assert_eq!(sc1, 0, "err: {serr1}");
        assert!(sout1.contains("5\t1 lines\n"), "sout1: {sout1}");

        let (sc0, sout0, serr0) = run_stat_sync(&["--lines".into(), "empty.txt".into()], &repo, &ctx_plain);
        assert_eq!(sc0, 0, "err: {serr0}");
        assert!(sout0.contains("0\t0 lines\n"), "sout0: {sout0}");

        let (sc2, sout2, serr2) = run_stat_sync(&["-l".into(), "two_no_nl.txt".into()], &repo, &ctx_plain);
        assert_eq!(sc2, 0, "err: {serr2}");
        assert!(sout2.contains("3\t2 lines\n"), "sout2: {sout2}");

        let (scf, soutf, serrf) = run_stat_sync(
            &["-c".into(), "%n:%s:%F".into(), "one_no_nl.txt".into()],
            &repo,
            &ctx_plain,
        );
        assert_eq!(scf, 0, "err: {serrf}");
        assert_eq!(soutf, "one_no_nl.txt:5:regular file\n");

        // 7. touch on existing Windows directory succeeds without Access Denied & enforces --root
        let (tc_dir, _tout, terr) = run_touch_sync(&["sub".into()], &repo, &ctx_plain);
        assert_eq!(tc_dir, 0, "touch dir err: {terr}");

        let touch_blocked = crate::shell::run_command_with_root(
            "touch ../outside/newfile.txt",
            Some(&repo_str),
            None,
            Some(&repo),
        )
        .await
        .unwrap();
        assert_ne!(touch_blocked.exit_code, 0);
        assert!(touch_blocked.stderr.contains("--root"));

        // 8. du: Windows drive-letter case normalization + -h remains human-readable while --help works
        let lower_cwd_s = {
            let s = repo.to_string_lossy().into_owned();
            let mut chars = s.chars();
            if let Some(first) = chars.next() {
                format!("{}{}", first.to_ascii_lowercase(), chars.as_str())
            } else {
                s
            }
        };
        let (dc, dout, derr) = run_du_sync(&["-h".into(), ".".into()], Path::new(&lower_cwd_s), &ctx_plain);
        assert_eq!(dc, 0, "du err: {derr}");
        assert!(dout.contains("\t.\n"), "dout: {dout}");
        assert!(dout.contains("\tsub\n"), "dout: {dout}");

        let (dc_abs, dout_abs, derr_abs) = run_du_sync(&["-s".into(), lower_cwd_s.clone()], &repo, &ctx_plain);
        assert_eq!(dc_abs, 0, "du abs err: {derr_abs}");
        if let Some(first_ch) = repo_str.chars().next().filter(|c| c.is_ascii_alphabetic()) {
            let upper_prefix = format!("{}:", first_ch.to_ascii_uppercase());
            assert!(dout_abs.contains(&upper_prefix), "dout_abs: {dout_abs}");
        }

        // 9. xargs -P returns 124 cleanly when aborted by timeout (even when child failed)
        let aborted_ctx = ExecCtx {
            stats: Arc::new(ExecStats::default()),
            root: None,
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        aborted_ctx.stats.abort_flag.store(true, Ordering::Relaxed);
        let (xin_r, mut xin_w) = deno_task_shell::pipe();
        xin_w.write_all(b"a\nb\nc\nd\n").unwrap();
        drop(xin_w);
        let (_xout_r, mut xout_w) = deno_task_shell::pipe();
        let (_xerr_r, mut xerr_w) = deno_task_shell::pipe();
        let x_code = run_xargs_sync(
            &["-P".into(), "2".into(), "-n1".into(), "echo".into()],
            &repo,
            &HashMap::new(),
            &aborted_ctx,
            xin_r,
            &mut xout_w,
            &mut xerr_w,
        );
        assert_eq!(x_code, 124);

        let x_timeout = crate::shell::run_command(
            "printf '1\\n2\\n3\\n4\\n' | xargs -P 2 -n1 awk 'BEGIN{for(i=0;i<90000000;i++){}}'",
            Some(&repo_str),
            Some(150),
        )
        .await
        .unwrap();
        assert_eq!(x_timeout.exit_code, 124, "stderr: {}", x_timeout.stderr);

        // 10. --help / -h exits 0 cleanly across all builtins_text commands
        for cmd in [
            "awk --help",
            "awk -h",
            "printf --help",
            "printf -h",
            "tr --help",
            "tr -h",
            "cut --help",
            "cut -h",
            "tee --help",
            "tee -h",
            "xargs --help",
            "xargs -h",
            "nl --help",
            "nl -h",
            "stat --help",
            "stat -h",
            "du --help",
            "basename --help",
            "basename -h",
            "dirname --help",
            "dirname -h",
            "realpath --help",
            "realpath -h",
            "touch --help",
            "touch -h",
            "which --help",
            "which -h",
            "env --help",
            "env -h",
            "fold --help",
            "fold -h",
            "compact --help",
            "compact -h",
        ] {
            let r = crate::shell::run_command(cmd, Some(&repo_str), None).await.unwrap();
            assert_eq!(r.exit_code, 0, "cmd={cmd} stderr={}", r.stderr);
            assert!(r.stdout.starts_with("usage: "), "cmd={cmd} out={}", r.stdout);
            assert!(r.stderr.is_empty(), "cmd={cmd} stderr={}", r.stderr);
        }

        workspace_cache::global().unwatch_root(&repo);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn printf_leading_dash_formats_double_dash_help_and_star_width() {
        for (cmd, expected) in [
            ("printf '-%s' ok", "-ok"),
            ("printf '-hello'", "-hello"),
            ("printf -- '-%s' ok", "-ok"),
            ("printf -- '-h'", "-h"),
            ("printf '-h %s' x", "-h x"),
            ("printf --", ""),
            ("printf '%*s' 4 a", "   a"),
            ("printf '%*s' -4 a", "a   "),
            ("printf '%.*s' 3 hello", "hel"),
            ("printf '%*.*f' 8 2 3.14159", "    3.14"),
        ] {
            let r = crate::shell::run_command(cmd, None, None).await.unwrap();
            assert_eq!(r.exit_code, 0, "cmd={cmd} stderr={}", r.stderr);
            assert_eq!(r.stdout, expected, "cmd={cmd}");
            assert!(r.stderr.is_empty(), "cmd={cmd} stderr={}", r.stderr);
        }

        for help_cmd in ["printf --help", "printf -h"] {
            let r = crate::shell::run_command(help_cmd, None, None).await.unwrap();
            assert_eq!(r.exit_code, 0, "cmd={help_cmd} stderr={}", r.stderr);
            assert!(r.stdout.starts_with("usage: "), "cmd={help_cmd} out={}", r.stdout);
            assert!(r.stderr.is_empty(), "cmd={help_cmd} stderr={}", r.stderr);
        }

        let clamped_w = format_printf("%*s", &["999999999".into(), "x".into()]);
        assert_eq!(clamped_w.len(), MAX_FMT_WIDTH);
        assert!(clamped_w.ends_with('x'));

        let clamped_p = format_printf("%.*f", &["999999999".into(), "1.5".into()]);
        assert!(clamped_p.len() <= MAX_FMT_WIDTH + 16);
        assert!(clamped_p.starts_with("1.500"));
    }

    #[tokio::test]
    async fn date_hostname_whoami_printenv_time_zero_spawn_and_edge_cases() {
        // 1. date: GNU default layout, -u, -I / -Iseconds, single-pass %%Y escape, --help, errors
        let r = crate::shell::run_command("date -u", None, None).await.unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert!(r.used_builtin && !r.used_external);
        let d_fields: Vec<&str> = r.stdout.split_whitespace().collect();
        assert_eq!(d_fields.len(), 6, "GNU `%a %b %e %H:%M:%S %Z %Y`: {}", r.stdout);
        assert_eq!(d_fields[4], "UTC", "{}", r.stdout);
        assert_eq!(d_fields[3].len(), 8, "{}", r.stdout);

        let r_local = crate::shell::run_command("date", None, None).await.unwrap();
        assert_eq!(r_local.exit_code, 0, "{}", r_local.stderr);
        assert_eq!(r_local.stdout.split_whitespace().count(), 6, "{}", r_local.stdout);
        assert!(r_local.stdout.split_whitespace().nth(4).unwrap().starts_with("UTC"));

        let r_iso = crate::shell::run_command("date -I", None, None).await.unwrap();
        assert_eq!(r_iso.exit_code, 0);
        let iso_s = r_iso.stdout.trim();
        assert_eq!(iso_s.len(), 10, "{iso_s}");
        assert_eq!(&iso_s[4..5], "-");

        let r_isec = crate::shell::run_command("date -u -Iseconds", None, None).await.unwrap();
        assert_eq!(r_isec.exit_code, 0);
        let isec_s = r_isec.stdout.trim();
        assert!(isec_s.ends_with('Z') && &isec_s[10..11] == "T", "{isec_s}");
        assert_eq!(isec_s.len(), 20, "{isec_s}");

        let r_isec_local = crate::shell::run_command("date -Iseconds", None, None).await.unwrap();
        assert_eq!(r_isec_local.exit_code, 0);
        let isl = r_isec_local.stdout.trim();
        assert_eq!(isl.len(), 25, "local ISO carries +HH:MM offset: {isl}");
        assert!(matches!(&isl[19..20], "+" | "-") && &isl[22..23] == ":", "{isl}");

        let r_unknown = crate::shell::run_command("date +%Q", None, None).await.unwrap();
        assert_eq!(r_unknown.exit_code, 1);
        assert!(r_unknown.stdout.is_empty());
        assert!(
            r_unknown.stderr.contains("unsupported format specifier '%Q'"),
            "{}",
            r_unknown.stderr
        );

        let r_esc = crate::shell::run_command("date -u +%%Y-%Y-%Z", None, None).await.unwrap();
        assert_eq!(r_esc.exit_code, 0, "{}", r_esc.stderr);
        assert!(
            r_esc.stdout.starts_with("%Y-20") && r_esc.stdout.trim_end().ends_with("-UTC"),
            "single-pass %%Y failed: {}",
            r_esc.stdout
        );

        let r_bad_date = crate::shell::run_command("date --bogus", None, None).await.unwrap();
        assert_ne!(r_bad_date.exit_code, 0);

        // 2. hostname & whoami: zero-spawn, honest flag rejection, env override
        let r_host = crate::shell::run_command("hostname", None, None).await.unwrap();
        assert_eq!(r_host.exit_code, 0, "{}", r_host.stderr);
        assert!(r_host.used_builtin && !r_host.used_external);
        assert!(!r_host.stdout.trim().is_empty());

        let r_host_ip = crate::shell::run_command("hostname -I", None, None).await.unwrap();
        assert_ne!(r_host_ip.exit_code, 0, "hostname -I must not lie with hostname");

        let r_host_env = crate::shell::run_command("COMPUTERNAME=custombox hostname -s", None, None)
            .await
            .unwrap();
        assert_eq!(r_host_env.exit_code, 0);
        assert_eq!(r_host_env.stdout.trim(), "custombox");

        let r_who = crate::shell::run_command("whoami", None, None).await.unwrap();
        assert_eq!(r_who.exit_code, 0, "{}", r_who.stderr);
        assert!(r_who.used_builtin && !r_who.used_external);
        assert!(!r_who.stdout.trim().is_empty());

        let r_who_env = crate::shell::run_command("USERDOMAIN=DEV USERNAME=alice whoami", None, None)
            .await
            .unwrap();
        assert_eq!(r_who_env.exit_code, 0);
        assert_eq!(r_who_env.stdout.trim(), r"DEV\alice");

        // 3. printenv: direct env, missing var exit 1, multi-var, env -i isolation, -0
        let r_pe = crate::shell::run_command("printenv PATH", None, None).await.unwrap();
        assert_eq!(r_pe.exit_code, 0, "{}", r_pe.stderr);
        assert!(r_pe.used_builtin && !r_pe.used_external);
        assert!(!r_pe.stdout.trim().is_empty());

        let r_pe_miss = crate::shell::run_command("printenv FASTSH_MISSING_VAR_XYZ", None, None)
            .await
            .unwrap();
        assert_eq!(r_pe_miss.exit_code, 1);

        let r_pe_clean = crate::shell::run_command("env -i printenv", None, None).await.unwrap();
        assert_eq!(r_pe_clean.exit_code, 0, "{}", r_pe_clean.stderr);
        assert!(
            r_pe_clean.stdout.is_empty(),
            "env -i printenv must not leak host env: {}",
            r_pe_clean.stdout
        );

        let r_pe_clean_path = crate::shell::run_command("env -i printenv PATH", None, None)
            .await
            .unwrap();
        assert_eq!(r_pe_clean_path.exit_code, 1);

        let r_pe_null = crate::shell::run_command("env -i A=1 B=2 printenv -0 A B", None, None)
            .await
            .unwrap();
        assert_eq!(r_pe_null.exit_code, 0, "{}", r_pe_null.stderr);
        assert_eq!(r_pe_null.stdout, "1\x002\x00");

        // 4. time: zero-spawn builtin, -p, stdin forwarding, missing cmd, external attribution
        let r_time = crate::shell::run_command("time echo hi", None, None).await.unwrap();
        assert_eq!(r_time.exit_code, 0, "{}", r_time.stderr);
        assert!(r_time.used_builtin && !r_time.used_external);
        assert_eq!(r_time.stdout, "hi\n");
        assert!(r_time.stderr.contains("real\t"), "{}", r_time.stderr);

        let r_time_p = crate::shell::run_command("time -p echo hi", None, None).await.unwrap();
        assert_eq!(r_time_p.exit_code, 0, "{}", r_time_p.stderr);
        assert!(r_time_p.stderr.contains("real "), "{}", r_time_p.stderr);

        let r_time_pipe = crate::shell::run_command("echo timed_stdin | time cat", None, None)
            .await
            .unwrap();
        assert_eq!(r_time_pipe.exit_code, 0, "{}", r_time_pipe.stderr);
        assert_eq!(r_time_pipe.stdout, "timed_stdin\n");
        assert!(r_time_pipe.stderr.contains("real\t"), "{}", r_time_pipe.stderr);

        let r_time_missing = crate::shell::run_command("time", None, None).await.unwrap();
        assert_eq!(r_time_missing.exit_code, 2);

        let r_time_ext = crate::shell::run_command(
            if cfg!(windows) { "time cmd /c echo ext_ok" } else { "time sh -c 'echo ext_ok'" },
            None,
            None,
        )
            .await
            .unwrap();
        assert_eq!(r_time_ext.exit_code, 0, "{}", r_time_ext.stderr);
        assert!(r_time_ext.used_external, "external cmd under time must set used_external");
        assert_eq!(r_time_ext.stdout.trim(), "ext_ok");

        // 5. --help works on all five new built-ins
        for help_cmd in [
            "date --help",
            "hostname --help",
            "whoami --help",
            "printenv --help",
            "time --help",
        ] {
            let r = crate::shell::run_command(help_cmd, None, None).await.unwrap();
            assert_eq!(r.exit_code, 0, "cmd={help_cmd} stderr={}", r.stderr);
            assert!(r.stdout.starts_with("usage: "), "cmd={help_cmd} out={}", r.stdout);
        }

        // 6. Verify jq postfix slicing/indexing from PR #22 already works on main's Pratt parser
        let r_jq1 = crate::shell::run_command(r#"echo '{"a":1,"b":2,"c":3}' | jq -c to_entries[0]"#, None, None)
            .await
            .unwrap();
        assert_eq!(r_jq1.exit_code, 0, "{}", r_jq1.stderr);
        assert!(r_jq1.stdout.contains(r#""key":"a""#), "{}", r_jq1.stdout);
        let r_jq2 = crate::shell::run_command(r#"echo '{"a":1,"b":2,"c":3}' | jq -c keys_unsorted[0:2][]"#, None, None)
            .await
            .unwrap();
        assert_eq!(r_jq2.exit_code, 0, "{}", r_jq2.stderr);
        assert!(r_jq2.stdout.contains("\"a\"") && r_jq2.stdout.contains("\"b\""), "{}", r_jq2.stdout);
    }

    #[tokio::test]
    async fn awk_deep_chains_reject_cleanly_and_drop_iteratively() {
        // 1. Moderate valid chain succeeds
        let ok_sum = vec!["1"; 33].join("+");
        let r_ok = crate::shell::run_command(
            &format!("awk 'BEGIN {{ print {ok_sum} }}'"),
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_ok.exit_code, 0, "stderr={}", r_ok.stderr);
        assert_eq!(r_ok.stdout.trim(), "33");

        // 2. Reported 25,000 `+` chain + implicit concat + cross-precedence chains fail cleanly
        let plus_25k = format!("BEGIN {{ print {} }}", vec!["1"; 25_001].join("+"));
        let err_plus = parse_awk_program(&plus_25k).unwrap_err();
        assert!(err_plus.contains("maximum depth"), "err={err_plus}");

        let concat_25k = format!("BEGIN {{ print {} }}", vec!["\"a\""; 25_001].join(" "));
        let err_concat = parse_awk_program(&concat_25k).unwrap_err();
        assert!(err_concat.contains("maximum depth"), "err={err_concat}");

        let cross_prec = format!(
            "BEGIN {{ print {}+{} }}",
            vec!["1"; 41].join("*"),
            vec!["1"; 40].join("+")
        );
        assert!(parse_awk_program(&cross_prec).is_err());

        // End-to-end via `awk -f` temp file (matches issue #50 repro)
        let awk_file = std::env::temp_dir().join(format!(
            "fastsh_awk_depth_repro_{}.awk",
            std::process::id()
        ));
        std::fs::write(&awk_file, &plus_25k).unwrap();
        let r_awk = crate::shell::run_command(
            &format!("awk -f \"{}\"", awk_file.display()),
            None,
            None,
        )
        .await
        .unwrap();
        let _ = std::fs::remove_file(&awk_file);
        assert_eq!(r_awk.exit_code, 2, "stderr={}", r_awk.stderr);
        assert!(r_awk.stderr.contains("maximum depth"), "stderr={}", r_awk.stderr);

        // 3. Tight-stack guard (512 KiB in debug -> guarantees wide ARM64 2 MiB headroom)
        std::thread::Builder::new()
            .name("awk_tight_stack".into())
            .stack_size(512 * 1024)
            .spawn(|| {
                let parens = format!("BEGIN {{ print {}1{} }}", "(".repeat(200), ")".repeat(200));
                assert!(parse_awk_program(&parens).is_err());
                let negs = format!("BEGIN {{ print {}1 }}", "-".repeat(200));
                assert!(parse_awk_program(&negs).is_err());
                let calls = format!("BEGIN {{ print {}1{} }}", "int(".repeat(200), ")".repeat(200));
                assert!(parse_awk_program(&calls).is_err());
            })
            .unwrap()
            .join()
            .unwrap();

        // 4. Synthetic 50,000-deep AwkExpr and AwkStmt drop iteratively without stack overflow
        let mut deep_expr = AwkExpr::Num(1.0);
        for _ in 0..50_000 {
            deep_expr = AwkExpr::BinOp {
                op: AwkBinOp::Add,
                lhs: Box::new(deep_expr),
                rhs: Box::new(AwkExpr::Num(1.0)),
            };
        }
        drop(deep_expr);

        let mut deep_stmt = AwkStmt::Noop;
        for _ in 0..50_000 {
            deep_stmt = AwkStmt::If {
                cond: AwkExpr::Num(0.0),
                then_b: vec![deep_stmt],
                else_b: Vec::new(),
            };
        }
        drop(deep_stmt);
    }

    #[tokio::test]
    async fn awk_field_index_cap_exits_2_and_skips_end() {
        let r = crate::shell::run_command(
            "printf 'hello\\n' | awk '{ $2000000 = 1 } END { print \"end\" }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(r.exit_code, 2, "stdout={} stderr={}", r.stdout, r.stderr);
        assert!(
            r.stderr.contains("exceeds maximum") && r.stderr.contains("2000000"),
            "{}",
            r.stderr
        );
        assert!(!r.stdout.contains("end"), "{}", r.stdout);
    }

    #[tokio::test]
    async fn awk_nf_assignment_rebuilds_record_and_split_skips_empty_matches() {
        let r = crate::shell::run_command(
            "printf 'a b c\\n' | awk '{ NF = 2; print $0 \"|\" $3 \"|\" NF }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(r.exit_code, 0, "{}", r.stderr);
        assert_eq!(r.stdout.trim(), "a b||2");

        let r_grow = crate::shell::run_command(
            "printf 'a b\\n' | awk 'BEGIN { OFS = \"-\" } { NF = 4; print; print NF }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_grow.exit_code, 0, "{}", r_grow.stderr);
        assert_eq!(r_grow.stdout, "a-b--\n4\n");

        let r_split = crate::shell::run_command(
            "awk 'BEGIN { n = split(\"a  b\", arr, / */); print n, arr[1], arr[2] }'",
            None,
            None,
        )
        .await
        .unwrap();
        assert_eq!(r_split.exit_code, 0, "{}", r_split.stderr);
        assert_eq!(r_split.stdout.trim(), "2 a b");
    }

    #[cfg(windows)]
    #[tokio::test]
    async fn text_builtins_treat_dev_null_as_empty_operand() {
        let dir = std::env::temp_dir().join(format!("fastsh_bt_devnull_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("f.txt"), "x y\n").unwrap();
        let cwd_s = dir.to_string_lossy().into_owned();
        for cmd in [
            "awk '{print $1}' /dev/null",
            "awk -f /dev/null f.txt",
            "cut -f1 /dev/null",
            "cut -d' ' -f1 NUL",
        ] {
            let r = crate::shell::run_command(cmd, Some(&cwd_s), None).await.unwrap();
            assert_eq!(r.exit_code, 0, "{cmd}: {}", r.stderr);
            assert!(r.stdout.is_empty(), "{cmd}: {}", r.stdout);
            assert!(r.stderr.is_empty(), "{cmd}: {}", r.stderr);
        }
        let r_awk = crate::shell::run_command("awk '{print $2}' f.txt /dev/null", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_awk.exit_code, 0, "{}", r_awk.stderr);
        assert_eq!(r_awk.stdout, "y\n");

        let r_stat = crate::shell::run_command("stat -c '%n %s %F' /dev/null", Some(&cwd_s), None)
            .await
            .unwrap();
        assert_eq!(r_stat.exit_code, 0, "{}", r_stat.stderr);
        assert_eq!(r_stat.stdout.trim(), "/dev/null 0 character special file");
        let r_stat_nul = crate::shell::run_command_with_root("stat NUL", Some(&cwd_s), None, Some(&dir))
            .await
            .unwrap();
        assert_eq!(r_stat_nul.exit_code, 0, "{}", r_stat_nul.stderr);
        assert!(r_stat_nul.stdout.contains("0 bytes"), "{}", r_stat_nul.stdout);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn date_pattern_formats_fixed_utc_instant_and_rejects_unknown_specifiers() {
        // 2026-12-14 13:55:50 UTC was a Monday.
        let secs = days_from_civil(2026, 12, 14) * 86_400 + 13 * 3600 + 55 * 60 + 50;
        assert_eq!(
            format_date_pattern(DATE_DEFAULT_FMT, secs, true).unwrap(),
            "Mon Dec 14 13:55:50 UTC 2026"
        );
        assert_eq!(
            format_date_pattern("%A %B %e|%j|%y|%I%p|%u%w|%z|%:z|%D|%R", secs, true).unwrap(),
            "Monday December 14|348|26|01PM|11|+0000|+00:00|12/14/26|13:55"
        );
        let early = days_from_civil(2026, 3, 5) * 86_400;
        assert_eq!(format_date_pattern("%e|%a", early, true).unwrap(), " 5|Thu");
        assert_eq!(format_date_pattern("100%%", secs, true).unwrap(), "100%");
        let err = format_date_pattern("%Y-%Q", secs, true).unwrap_err();
        assert!(err.contains("unsupported format specifier '%Q'"), "{err}");
        assert!(format_date_pattern("%:x", secs, true).is_err());
    }

    #[test]
    fn local_time_helper_is_consistent_with_its_offset() {
        let secs = 1_800_000_000i64;
        let (y, m, d, h, mi, s, off, zone) = local_ymdhms_from_secs(secs);
        let local_secs = days_from_civil(y as i64, m as i64, d as i64) * 86_400
            + h as i64 * 3600
            + mi as i64 * 60
            + s as i64;
        assert_eq!(local_secs - secs, off as i64);
        assert!(off.abs() <= 18 * 3600);
        assert!(zone.starts_with("UTC") && !zone.contains(' '), "{zone}");
        assert_eq!(utc_offset_label(0), "UTC");
        assert_eq!(utc_offset_label(19_800), "UTC+05:30");
        assert_eq!(utc_offset_label(-28_800), "UTC-08:00");
        assert_eq!(days_from_civil(1970, 1, 1), 0);
        assert_eq!(days_from_civil(2000, 3, 1), 11_017);
    }
}

#[cfg(all(test, unix))]
mod unix_tests {
    fn system(cmd: &str, args: &[&str]) -> String {
        let out = std::process::Command::new(cmd).args(args).output().unwrap();
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }

    /// Oracles: `/bin/hostname` and `/usr/bin/id -un`, with no Windows variables in the env.
    #[test]
    fn hostname_and_whoami_fall_back_to_the_system_names() {
        let env = std::collections::HashMap::new();
        if std::env::var_os("COMPUTERNAME").is_none() {
            let (code, out, _) = super::run_hostname_sync(&[], &env);
            assert_eq!((code, out.trim()), (0, system("/bin/hostname", &[]).as_str()));
        }
        if std::env::var_os("USERNAME").is_none() && std::env::var_os("USERDOMAIN").is_none() {
            let (code, out, _) = super::run_whoami_sync(&[], &env);
            assert_eq!((code, out.trim()), (0, system("/usr/bin/id", &["-un"]).as_str()));
        }
    }

    /// Oracle: the system `date +%z` for the same process time zone.
    #[test]
    fn local_utc_offset_matches_system_date() {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs() as i64;
        let out = std::process::Command::new("/bin/date").arg("+%z").output().unwrap();
        let z = String::from_utf8(out.stdout).unwrap();
        let z = z.trim();
        let sign = if z.starts_with('-') { -1 } else { 1 };
        let h: i32 = z[1..3].parse().unwrap();
        let m: i32 = z[3..5].parse().unwrap();
        assert_eq!(super::local_utc_offset_secs(now), Some(sign * (h * 3600 + m * 60)));
    }
}
