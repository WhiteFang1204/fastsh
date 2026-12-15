use std::collections::HashMap;
use std::ffi::OsString;
use std::fs::File;
use std::io::{self, BufWriter, Read, Write};
use std::path::Path;
use std::sync::atomic::Ordering;

use deno_task_shell::{
    ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader, ShellPipeWriter,
};
use encoding_rs::{CoderResult, DecoderResult, Encoder, EncoderResult, Encoding, UTF_16BE, UTF_16LE, UTF_8};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use grep_searcher::Encoding as GrepEncoding;

use crate::args::{FlagSpec, ParseOptions, PosixArgParser};
use crate::atomic_fs::SafeAtomicFile;
use crate::shell::{arg_strings, ExecCtx, PathAccess};

/// Adapters bridging `deno_task_shell` pipe handles (which expose inherent `read`/`write_all`)
/// to `std::io::Read` / `std::io::Write` for true streaming without buffering.
pub(crate) struct PipeReaderAdapter(pub(crate) ShellPipeReader);

impl Read for PipeReaderAdapter {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.read(buf)
    }
}

struct PipeWriterAdapter<'a>(&'a mut ShellPipeWriter);

impl Write for PipeWriterAdapter<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.write_all(buf)?;
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Bounded prefix size used to sniff UTF-8 vs fallback encodings without reading whole files.
pub(crate) const FALLBACK_PROBE_BYTES: usize = 64 * 1024;
const STREAM_CHUNK_BYTES: usize = 64 * 1024;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct IconvTargetFlags {
    ignore: bool,
    translit: bool,
}

fn split_encoding_suffixes(label: &str) -> (&str, IconvTargetFlags) {
    let mut base = label.trim();
    let mut flags = IconvTargetFlags::default();
    loop {
        let lower = base.to_ascii_lowercase();
        if lower.ends_with("//ignore") {
            flags.ignore = true;
            base = base[..base.len() - "//ignore".len()].trim_end();
        } else if lower.ends_with("//translit") {
            flags.translit = true;
            base = base[..base.len() - "//translit".len()].trim_end();
        } else {
            break;
        }
    }
    (base, flags)
}

/// Explicit encoding mode requested by `-E/--encoding` or defaulted to automatic handling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EncodingMode {
    /// Default UTF-8 search with BOM sniffing and optional `FASTSH_FALLBACK_ENCODING`.
    Auto,
    /// Disable BOM sniffing and fallback transcoding (`-E none`).
    None,
    /// Force transcoding (or strict UTF-8 without fallback) using a concrete encoding.
    Explicit(&'static Encoding),
}

impl EncodingMode {
    pub(crate) fn bom_sniffing(self) -> bool {
        matches!(self, Self::Auto) || matches!(self, Self::Explicit(enc) if enc == UTF_8)
    }
}

/// Resolves an `-E/--encoding` label (WHATWG labels plus common Windows code-page aliases).
///
/// Supports optional `iconv`-style `//IGNORE` / `//TRANSLIT` suffixes and rejects
/// `"replacement"` / `"iso-2022-kr"` replacement encodings to match `grep-searcher`.
pub(crate) fn resolve_encoding_mode(label: &str) -> Result<EncodingMode, String> {
    let trimmed = label.trim();
    if trimmed.is_empty() {
        return Ok(EncodingMode::Auto);
    }
    let (base, _) = split_encoding_suffixes(trimmed);
    let norm = base.trim().to_ascii_lowercase();
    if norm.is_empty() {
        return Err(format!("unsupported encoding '{label}'"));
    }
    if norm == "auto" {
        return Ok(EncodingMode::Auto);
    }
    if norm == "none" {
        return Ok(EncodingMode::None);
    }
    let mapped = match norm.as_str() {
        "cp932" | "ms932" | "windows-31j" | "sjis" | "shift_jis" | "shift-jis" => {
            Some(encoding_rs::SHIFT_JIS)
        }
        "cp936" | "ms936" | "gbk" | "gb2312" => Some(encoding_rs::GBK),
        "gb18030" => Some(encoding_rs::GB18030),
        "cp949" | "ms949" | "euc-kr" | "euckr" => Some(encoding_rs::EUC_KR),
        "cp950" | "ms950" | "big5" => Some(encoding_rs::BIG5),
        "euc-jp" | "eucjp" => Some(encoding_rs::EUC_JP),
        "cp1252" | "latin1" | "iso-8859-1" => Some(encoding_rs::WINDOWS_1252),
        "utf8" | "utf-8" => Some(UTF_8),
        "utf16le" | "utf-16le" => Some(UTF_16LE),
        "utf16be" | "utf-16be" => Some(UTF_16BE),
        other => Encoding::for_label_no_replacement(other.as_bytes()),
    };
    mapped
        .map(EncodingMode::Explicit)
        .ok_or_else(|| format!("unsupported encoding '{label}'"))
}

/// Resolves a concrete encoding for `iconv -f`/`-t` (rejects `"auto"` and `"none"`).
pub(crate) fn resolve_concrete_encoding(label: &str) -> Result<&'static Encoding, String> {
    match resolve_encoding_mode(label)? {
        EncodingMode::Explicit(enc) => Ok(enc),
        EncodingMode::Auto | EncodingMode::None => Err(format!("unsupported encoding '{label}'")),
    }
}

/// Converts a concrete `encoding_rs` encoding into a `grep_searcher::Encoding`.
///
/// Returns `None` for UTF-8 because `grep_searcher` searches UTF-8 natively without transcoding.
pub(crate) fn to_grep_encoding(enc: &'static Encoding) -> Option<GrepEncoding> {
    if enc == UTF_8 {
        None
    } else {
        GrepEncoding::new(enc.name()).ok()
    }
}

/// Reads the search fallback encoding from a shell env map or process env fallback.
///
/// An explicit `FASTSH_FALLBACK_ENCODING` wins, an explicitly disabled value stays disabled,
/// and an unset value uses the active Windows console/OEM/CJK-ACP code page, matching
/// [`decode_bytes_smart`].
///
/// When `env` is `Some(map)`, only the shell env map is consulted so `unset` / `env -i`
/// cannot resurrect a host `FASTSH_FALLBACK_ENCODING`. When `env` is `None`, the process
/// environment is consulted directly.
pub(crate) fn fallback_encoding_from_env_map(
    env: Option<&HashMap<OsString, OsString>>,
) -> Option<&'static Encoding> {
    let pref = fallback_preference_from_env_map(env);
    let sys = if matches!(pref, FallbackPreference::Unset) {
        system_console_encoding()
    } else {
        None
    };
    fallback_encoding_with_system(pref, sys)
}

/// Maps `pref` to a fallback encoding, using `sys_fallback` only when the preference is unset.
fn fallback_encoding_with_system(
    pref: FallbackPreference,
    sys_fallback: Option<&'static Encoding>,
) -> Option<&'static Encoding> {
    match pref {
        FallbackPreference::Explicit(enc) => Some(enc),
        FallbackPreference::Unset => sys_fallback,
        FallbackPreference::Disabled => None,
    }
}

/// Tri-state fallback encoding preference resolved from `FASTSH_FALLBACK_ENCODING`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FallbackPreference {
    /// Explicit non-UTF-8 fallback encoding requested via `FASTSH_FALLBACK_ENCODING`.
    Explicit(&'static Encoding),
    /// Explicitly disabled (`none`, `utf-8`, empty, or invalid value in env).
    Disabled,
    /// Not set in the effective environment — callers may apply active Windows codepage fallback.
    Unset,
}

/// Resolves `FASTSH_FALLBACK_ENCODING` into a tri-state [`FallbackPreference`].
pub(crate) fn fallback_preference_from_env_map(
    env: Option<&HashMap<OsString, OsString>>,
) -> FallbackPreference {
    if let Some(map) = env {
        fallback_preference_from_env_with_host(Some(map), None)
    } else {
        let host = std::env::var("FASTSH_FALLBACK_ENCODING").ok();
        fallback_preference_from_env_with_host(None, host.as_deref())
    }
}

fn fallback_preference_from_env_with_host(
    env: Option<&HashMap<OsString, OsString>>,
    host_fallback: Option<&str>,
) -> FallbackPreference {
    let raw = match env {
        Some(map) => match find_env_var_ci(map, "FASTSH_FALLBACK_ENCODING") {
            Some(v) => v,
            None => return FallbackPreference::Unset,
        },
        None => match host_fallback {
            Some(v) => v.to_string(),
            None => return FallbackPreference::Unset,
        },
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return FallbackPreference::Disabled;
    }
    match resolve_encoding_mode(trimmed) {
        Ok(EncodingMode::Explicit(enc)) if enc != UTF_8 => FallbackPreference::Explicit(enc),
        Ok(EncodingMode::Auto) => FallbackPreference::Unset,
        _ => FallbackPreference::Disabled,
    }
}

#[cfg(test)]
fn fallback_encoding_from_env_with_host(
    env: Option<&HashMap<OsString, OsString>>,
    host_fallback: Option<&str>,
) -> Option<&'static Encoding> {
    match fallback_preference_from_env_with_host(env, host_fallback) {
        FallbackPreference::Explicit(enc) => Some(enc),
        FallbackPreference::Disabled | FallbackPreference::Unset => None,
    }
}

#[cfg(windows)]
#[link(name = "kernel32")]
extern "system" {
    fn GetConsoleOutputCP() -> u32;
    fn GetOEMCP() -> u32;
    fn GetACP() -> u32;
}

/// Maps a Windows code page identifier to its corresponding `encoding_rs` encoding.
#[cfg_attr(not(windows), allow(dead_code))]
pub(crate) fn windows_codepage_to_encoding(cp: u32) -> Option<&'static Encoding> {
    match cp {
        866 => Some(encoding_rs::IBM866),
        874 => Some(encoding_rs::WINDOWS_874),
        932 => Some(encoding_rs::SHIFT_JIS),
        936 => Some(encoding_rs::GBK),
        949 => Some(encoding_rs::EUC_KR),
        950 => Some(encoding_rs::BIG5),
        1250 => Some(encoding_rs::WINDOWS_1250),
        1251 => Some(encoding_rs::WINDOWS_1251),
        1252 => Some(encoding_rs::WINDOWS_1252),
        1253 => Some(encoding_rs::WINDOWS_1253),
        1254 => Some(encoding_rs::WINDOWS_1254),
        1255 => Some(encoding_rs::WINDOWS_1255),
        1256 => Some(encoding_rs::WINDOWS_1256),
        1257 => Some(encoding_rs::WINDOWS_1257),
        1258 => Some(encoding_rs::WINDOWS_1258),
        54936 => Some(encoding_rs::GB18030),
        _ => None,
    }
}

/// Picks an automatic Windows fallback encoding from `(GetConsoleOutputCP, GetOEMCP, GetACP)`.
///
/// - Attached non-UTF-8 console code page wins first (e.g. `chcp 936`, `932`, `949`, `950`, `1252`).
/// - Detached MCP stdio (`console_cp == 0`) or UTF-8 consoles (`65001`) fall back to a mapped
///   OEM code page (`932`/`936`/`949`/`950`/`866`/`874`) or a CJK MBCS ANSI code page, avoiding
///   blindly treating invalid UTF-8 as single-byte Windows-1252 on Western CP437/65001 hosts.
#[cfg_attr(not(windows), allow(dead_code))]
pub(crate) fn detect_windows_codepage_encoding(
    console_cp: u32,
    oem_cp: u32,
    acp: u32,
) -> Option<&'static Encoding> {
    if console_cp != 0 && console_cp != 65001 {
        if let Some(enc) = windows_codepage_to_encoding(console_cp) {
            return Some(enc);
        }
    }
    if oem_cp != 0 && oem_cp != 65001 {
        if let Some(enc) = windows_codepage_to_encoding(oem_cp) {
            return Some(enc);
        }
    }
    if matches!(acp, 932 | 936 | 949 | 950 | 54936) {
        return windows_codepage_to_encoding(acp);
    }
    None
}

/// Returns the active Windows console/OEM/CJK-ACP fallback encoding, if any.
pub(crate) fn system_console_encoding() -> Option<&'static Encoding> {
    #[cfg(windows)]
    {
        let (console_cp, oem_cp, acp) = unsafe { (GetConsoleOutputCP(), GetOEMCP(), GetACP()) };
        detect_windows_codepage_encoding(console_cp, oem_cp, acp)
    }
    #[cfg(not(windows))]
    {
        None
    }
}

/// Decoded UTF-8 text together with lossy-replacement diagnostics.
pub(crate) struct DecodedText {
    pub text: String,
    /// Number of invalid UTF-8 byte sequences replaced with `U+FFFD` (excluding binary NUL streams
    /// and literal `U+FFFD` sequences already present in the input).
    pub invalid_sequences: usize,
    /// `true` when the raw payload was non-UTF-8, non-UTF-16 binary data (contains NUL bytes)
    /// and had to fall back to lossy UTF-8 replacement.
    pub is_binary: bool,
}

fn decode_utf8_lossy_counted(
    bytes: &[u8],
    report_replacements: bool,
    is_binary: bool,
) -> DecodedText {
    let mut out = String::with_capacity(bytes.len());
    let mut rest = bytes;
    let mut invalid_sequences = 0usize;
    loop {
        match std::str::from_utf8(rest) {
            Ok(valid) => {
                out.push_str(valid);
                break;
            }
            Err(err) => {
                let (valid, after) = rest.split_at(err.valid_up_to());
                // SAFETY: `valid_up_to()` is guaranteed to be a valid UTF-8 prefix.
                out.push_str(unsafe { std::str::from_utf8_unchecked(valid) });
                out.push('\u{FFFD}');
                if report_replacements {
                    invalid_sequences += 1;
                }
                match err.error_len() {
                    Some(len) => rest = &after[len..],
                    None => break,
                }
            }
        }
    }
    DecodedText {
        text: out,
        invalid_sequences,
        is_binary,
    }
}

fn decode_utf16_if_text(body: &[u8], enc: &'static Encoding) -> Option<String> {
    if !probe_needs_fallback(
        &body[..body.len().min(FALLBACK_PROBE_BYTES)],
        body.len() <= FALLBACK_PROBE_BYTES,
        enc,
        false,
    ) {
        return None;
    }
    let (cow, _) = enc.decode_without_bom_handling(body);
    Some(cow.into_owned())
}

/// Decodes the body after an explicit UTF-16 BOM. Unlike `decode_utf16_if_text`, the BOM already
/// identifies the encoding, so an empty body (`FF FE` alone) and NUL-free bodies that happen to be
/// valid UTF-8 (e.g. `漢字` = `22 6F 57 5B` in UTF-16LE) must still decode as UTF-16 instead of
/// falling back to lossy UTF-8. Rejects malformed UTF-16 and decoded U+0000 (binary payloads).
fn decode_utf16_bom_body(body: &[u8], enc: &'static Encoding) -> Option<String> {
    if body.is_empty() {
        return Some(String::new());
    }
    let probe = &body[..body.len().min(FALLBACK_PROBE_BYTES)];
    let complete = body.len() <= FALLBACK_PROBE_BYTES;
    let mut decoder = enc.new_decoder_without_bom_handling();
    let mut src = probe;
    let mut scratch = String::with_capacity(probe.len().clamp(16, 8192));
    loop {
        scratch.clear();
        let (res, read) = decoder.decode_to_string_without_replacement(src, &mut scratch, complete);
        if memchr::memchr(0, scratch.as_bytes()).is_some() {
            return None;
        }
        src = &src[read..];
        match res {
            DecoderResult::InputEmpty => break,
            DecoderResult::OutputFull => {
                if read == 0 {
                    return None;
                }
            }
            DecoderResult::Malformed(_, _) => return None,
        }
    }
    let (cow, _) = enc.decode_without_bom_handling(body);
    Some(cow.into_owned())
}

/// Decodes raw bytes to UTF-8 text strictly first, falling back to UTF-16 BOM, explicit
/// `FASTSH_FALLBACK_ENCODING`, or an optional system console/OEM/MBCS encoding before
/// resorting to lossy `U+FFFD` replacement.
pub(crate) fn decode_bytes_with_system_fallback(
    bytes: &[u8],
    pref: FallbackPreference,
    sys_fallback: Option<&'static Encoding>,
) -> DecodedText {
    if bytes.is_empty() {
        return DecodedText {
            text: String::new(),
            invalid_sequences: 0,
            is_binary: false,
        };
    }

    // Explicit BOM-less UTF-16 fallback must run before `from_utf8` because ASCII UTF-16
    // contains NUL bytes that are technically valid UTF-8.
    if let FallbackPreference::Explicit(enc) = pref {
        if is_utf16_encoding(enc)
            && !bytes.starts_with(&[0xFF, 0xFE])
            && !bytes.starts_with(&[0xFE, 0xFF])
            && memchr::memchr(0, &bytes[..bytes.len().min(FALLBACK_PROBE_BYTES)]).is_some()
        {
            if let Some(decoded) = decode_utf16_if_text(bytes, enc) {
                return DecodedText {
                    text: decoded,
                    invalid_sequences: 0,
                    is_binary: false,
                };
            }
        }
    }

    let err_offset = match std::str::from_utf8(bytes) {
        Ok(valid) => {
            return DecodedText {
                text: valid.to_string(),
                invalid_sequences: 0,
                is_binary: false,
            };
        }
        Err(err) => err.valid_up_to(),
    };

    // UTF-16LE / UTF-16BE BOM detection (both BOMs are invalid UTF-8 so zero cost on UTF-8).
    if bytes.starts_with(&[0xFF, 0xFE]) {
        if let Some(decoded) = decode_utf16_bom_body(&bytes[2..], UTF_16LE) {
            return DecodedText {
                text: decoded,
                invalid_sequences: 0,
                is_binary: false,
            };
        }
    } else if bytes.starts_with(&[0xFE, 0xFF]) {
        if let Some(decoded) = decode_utf16_bom_body(&bytes[2..], UTF_16BE) {
            return DecodedText {
                text: decoded,
                invalid_sequences: 0,
                is_binary: false,
            };
        }
    }

    let head_probe = &bytes[..bytes.len().min(FALLBACK_PROBE_BYTES)];
    let tail_end = err_offset
        .saturating_add(FALLBACK_PROBE_BYTES)
        .min(bytes.len());
    let non_utf8_probe = &bytes[err_offset..tail_end];
    let has_nul =
        memchr::memchr(0, head_probe).is_some() || memchr::memchr(0, non_utf8_probe).is_some();

    match pref {
        FallbackPreference::Explicit(enc) => {
            if is_utf16_encoding(enc) || !has_nul {
                let (cow, had_errors) = enc.decode_without_bom_handling(bytes);
                let invalid = if had_errors && !has_nul { 1 } else { 0 };
                return DecodedText {
                    text: cow.into_owned(),
                    invalid_sequences: invalid,
                    is_binary: false,
                };
            }
        }
        FallbackPreference::Unset => {
            if !has_nul {
                if let Some(sys_enc) = sys_fallback {
                    if probe_needs_fallback(
                        non_utf8_probe,
                        tail_end >= bytes.len(),
                        sys_enc,
                        false,
                    ) {
                        let (cow, had_errors) = sys_enc.decode_without_bom_handling(bytes);
                        return DecodedText {
                            text: cow.into_owned(),
                            invalid_sequences: usize::from(had_errors),
                            is_binary: false,
                        };
                    }
                }
            }
        }
        FallbackPreference::Disabled => {}
    }

    let report = !has_nul && !matches!(pref, FallbackPreference::Disabled);
    decode_utf8_lossy_counted(bytes, report, has_nul)
}

/// Detected source text encoding for lossless in-place round-trips (e.g. `sed -i`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SourceEncoding {
    Utf8,
    Utf16Le { bom: bool },
    Utf16Be { bom: bool },
    Codepage(&'static Encoding),
}

/// Decodes raw bytes with `pref` and optional live Windows console/OEM/CJK-ACP fallback,
/// also returning the detected `SourceEncoding` so in-place editors can re-encode back
/// without silently changing file encoding or stripping BOMs.
pub(crate) fn decode_bytes_smart_with_encoding(
    bytes: &[u8],
    pref: FallbackPreference,
    allow_os_codepage: bool,
) -> (DecodedText, SourceEncoding) {
    let sys = if allow_os_codepage && matches!(pref, FallbackPreference::Unset) {
        system_console_encoding()
    } else {
        None
    };
    decode_bytes_with_system_fallback_and_encoding(bytes, pref, sys)
}

fn decode_bytes_with_system_fallback_and_encoding(
    bytes: &[u8],
    pref: FallbackPreference,
    sys_fallback: Option<&'static Encoding>,
) -> (DecodedText, SourceEncoding) {
    if bytes.is_empty() {
        return (
            DecodedText {
                text: String::new(),
                invalid_sequences: 0,
                is_binary: false,
            },
            SourceEncoding::Utf8,
        );
    }

    if let FallbackPreference::Explicit(enc) = pref {
        if is_utf16_encoding(enc)
            && !bytes.starts_with(&[0xFF, 0xFE])
            && !bytes.starts_with(&[0xFE, 0xFF])
            && memchr::memchr(0, &bytes[..bytes.len().min(FALLBACK_PROBE_BYTES)]).is_some()
        {
            if let Some(decoded) = decode_utf16_if_text(bytes, enc) {
                let src_enc = if std::ptr::eq(enc, UTF_16LE) {
                    SourceEncoding::Utf16Le { bom: false }
                } else {
                    SourceEncoding::Utf16Be { bom: false }
                };
                return (
                    DecodedText {
                        text: decoded,
                        invalid_sequences: 0,
                        is_binary: false,
                    },
                    src_enc,
                );
            }
        }
    }

    let err_offset = match std::str::from_utf8(bytes) {
        Ok(valid) => {
            return (
                DecodedText {
                    text: valid.to_string(),
                    invalid_sequences: 0,
                    is_binary: false,
                },
                SourceEncoding::Utf8,
            );
        }
        Err(err) => err.valid_up_to(),
    };

    if bytes.starts_with(&[0xFF, 0xFE]) {
        if let Some(decoded) = decode_utf16_bom_body(&bytes[2..], UTF_16LE) {
            return (
                DecodedText {
                    text: decoded,
                    invalid_sequences: 0,
                    is_binary: false,
                },
                SourceEncoding::Utf16Le { bom: true },
            );
        }
    } else if bytes.starts_with(&[0xFE, 0xFF]) {
        if let Some(decoded) = decode_utf16_bom_body(&bytes[2..], UTF_16BE) {
            return (
                DecodedText {
                    text: decoded,
                    invalid_sequences: 0,
                    is_binary: false,
                },
                SourceEncoding::Utf16Be { bom: true },
            );
        }
    }

    let head_probe = &bytes[..bytes.len().min(FALLBACK_PROBE_BYTES)];
    let tail_end = err_offset
        .saturating_add(FALLBACK_PROBE_BYTES)
        .min(bytes.len());
    let non_utf8_probe = &bytes[err_offset..tail_end];
    let has_nul =
        memchr::memchr(0, head_probe).is_some() || memchr::memchr(0, non_utf8_probe).is_some();

    match pref {
        FallbackPreference::Explicit(enc) => {
            if is_utf16_encoding(enc) || !has_nul {
                let (cow, had_errors) = enc.decode_without_bom_handling(bytes);
                let invalid = if had_errors && !has_nul { 1 } else { 0 };
                let src_enc = if std::ptr::eq(enc, UTF_16LE) {
                    SourceEncoding::Utf16Le { bom: false }
                } else if std::ptr::eq(enc, UTF_16BE) {
                    SourceEncoding::Utf16Be { bom: false }
                } else {
                    SourceEncoding::Codepage(enc)
                };
                return (
                    DecodedText {
                        text: cow.into_owned(),
                        invalid_sequences: invalid,
                        is_binary: false,
                    },
                    src_enc,
                );
            }
        }
        FallbackPreference::Unset => {
            if !has_nul {
                if let Some(sys_enc) = sys_fallback {
                    if probe_needs_fallback(
                        non_utf8_probe,
                        tail_end >= bytes.len(),
                        sys_enc,
                        false,
                    ) {
                        let (cow, had_errors) = sys_enc.decode_without_bom_handling(bytes);
                        return (
                            DecodedText {
                                text: cow.into_owned(),
                                invalid_sequences: usize::from(had_errors),
                                is_binary: false,
                            },
                            SourceEncoding::Codepage(sys_enc),
                        );
                    }
                }
            }
        }
        FallbackPreference::Disabled => {}
    }

    let report = !has_nul && !matches!(pref, FallbackPreference::Disabled);
    (decode_utf8_lossy_counted(bytes, report, has_nul), SourceEncoding::Utf8)
}

/// Encodes edited text back into its detected `SourceEncoding` without silent lossy conversion.
pub(crate) fn encode_text_for_source(text: &str, enc: SourceEncoding) -> Result<Vec<u8>, String> {
    match enc {
        SourceEncoding::Utf8 => Ok(text.as_bytes().to_vec()),
        SourceEncoding::Utf16Le { bom } => {
            let mut out = Vec::with_capacity(text.len() * 2 + if bom { 2 } else { 0 });
            if bom {
                out.extend_from_slice(&[0xFF, 0xFE]);
            }
            for u in text.encode_utf16() {
                out.extend_from_slice(&u.to_le_bytes());
            }
            Ok(out)
        }
        SourceEncoding::Utf16Be { bom } => {
            let mut out = Vec::with_capacity(text.len() * 2 + if bom { 2 } else { 0 });
            if bom {
                out.extend_from_slice(&[0xFE, 0xFF]);
            }
            for u in text.encode_utf16() {
                out.extend_from_slice(&u.to_be_bytes());
            }
            Ok(out)
        }
        SourceEncoding::Codepage(cp) => {
            let (cow, _, had_unmappable) = cp.encode(text);
            if had_unmappable {
                return Err(format!(
                    "edited text contains characters unrepresentable in {}",
                    cp.name()
                ));
            }
            Ok(cow.into_owned())
        }
    }
}

/// Proves that `decoded` + `src_enc` form a lossless byte-exact round-trip of `raw_bytes`
/// before any in-place text editor (`sed -i`) mutates a file on disk.
pub(crate) fn verify_lossless_source_roundtrip(
    raw_bytes: &[u8],
    decoded: &DecodedText,
    src_enc: SourceEncoding,
) -> Result<(), String> {
    if decoded.is_binary {
        return Err("refusing to edit binary file in-place".to_string());
    }
    let roundtrip_exact = decoded.invalid_sequences == 0
        && match src_enc {
            SourceEncoding::Utf8 => decoded.text.as_bytes() == raw_bytes,
            _ => encode_text_for_source(&decoded.text, src_enc)
                .is_ok_and(|reencoded| reencoded == raw_bytes),
        };
    if !roundtrip_exact {
        return Err(
            "refusing to edit non-UTF-8 file in-place without lossless encoding (set FASTSH_FALLBACK_ENCODING=<enc>)"
                .to_string(),
        );
    }
    Ok(())
}

/// Decodes raw bytes with `pref` and optional live Windows console/OEM/CJK-ACP fallback.
pub(crate) fn decode_bytes_smart(
    bytes: &[u8],
    pref: FallbackPreference,
    allow_os_codepage: bool,
) -> DecodedText {
    let sys = if allow_os_codepage && matches!(pref, FallbackPreference::Unset) {
        system_console_encoding()
    } else {
        None
    };
    decode_bytes_with_system_fallback(bytes, pref, sys)
}

/// Zero-copy fast path for owned `Vec<u8>` when already valid UTF-8.
pub(crate) fn decode_vec_smart(
    bytes: Vec<u8>,
    pref: FallbackPreference,
    allow_os_codepage: bool,
) -> DecodedText {
    decode_vec_smart_preserving_binary(bytes, pref, allow_os_codepage, false).0
}

/// Like `decode_vec_smart`, and when `preserve_binary` is `true` and the payload is
/// binary (invalid UTF-8 containing NUL bytes, not UTF-16 text), also returns the
/// untouched raw bytes so non-TTY CLI stdout can pass binary streams through intact.
pub(crate) fn decode_vec_smart_preserving_binary(
    bytes: Vec<u8>,
    pref: FallbackPreference,
    allow_os_codepage: bool,
    preserve_binary: bool,
) -> (DecodedText, Option<Vec<u8>>) {
    if bytes.is_empty() {
        return (
            DecodedText {
                text: String::new(),
                invalid_sequences: 0,
                is_binary: false,
            },
            None,
        );
    }
    let explicit_utf16 =
        matches!(pref, FallbackPreference::Explicit(enc) if is_utf16_encoding(enc));
    if !explicit_utf16 {
        match String::from_utf8(bytes) {
            Ok(text) => {
                return (
                    DecodedText {
                        text,
                        invalid_sequences: 0,
                        is_binary: false,
                    },
                    None,
                );
            }
            Err(err) => {
                let raw = err.into_bytes();
                let dec = decode_bytes_smart(&raw, pref, allow_os_codepage);
                let kept = (preserve_binary && dec.is_binary).then_some(raw);
                return (dec, kept);
            }
        }
    }
    let dec = decode_bytes_smart(&bytes, pref, allow_os_codepage);
    let kept = (preserve_binary && dec.is_binary).then_some(bytes);
    (dec, kept)
}

/// Appends a single actionable stderr diagnostic when invalid non-UTF-8 text bytes were
/// lossily replaced with `U+FFFD` at the command boundary.
pub(crate) fn append_lossy_encoding_warning(stderr: &mut String, invalid_sequences: usize) {
    if invalid_sequences == 0 {
        return;
    }
    if !stderr.is_empty() && !stderr.ends_with('\n') {
        stderr.push('\n');
    }
    let hint = system_console_encoding()
        .map(|e| e.name().to_ascii_lowercase())
        .unwrap_or_else(|| "gbk".to_string());
    stderr.push_str(&format!(
        "[encoding: {invalid_sequences} invalid UTF-8 sequence(s) replaced — set FASTSH_FALLBACK_ENCODING={hint}]\n"
    ));
}

fn find_env_var_ci(map: &HashMap<OsString, OsString>, target: &str) -> Option<String> {
    if let Some(v) = map.get(std::ffi::OsStr::new(target)) {
        return Some(v.to_string_lossy().into_owned());
    }
    map.iter()
        .find(|(k, _)| k.to_str().is_some_and(|s| s.eq_ignore_ascii_case(target)))
        .map(|(_, v)| v.to_string_lossy().into_owned())
}

fn has_bom(bytes: &[u8]) -> Option<usize> {
    if bytes.starts_with(&[0xFF, 0xFE]) || bytes.starts_with(&[0xFE, 0xFF]) {
        Some(2)
    } else if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        Some(3)
    } else {
        None
    }
}

fn is_valid_utf8_prefix(bytes: &[u8], complete: bool) -> bool {
    match std::str::from_utf8(bytes) {
        Ok(_) => true,
        Err(e) => !complete && e.error_len().is_none(),
    }
}

pub(crate) fn is_utf16_encoding(enc: &'static Encoding) -> bool {
    enc == UTF_16LE || enc == UTF_16BE
}

/// Returns `true` when `probe` is non-UTF-8 (and non-BOM) text decodable cleanly with `fallback`.
///
/// Only the bounded prefix (`<= FALLBACK_PROBE_BYTES`) needs inspection:
/// - Files starting with a UTF-8/UTF-16 BOM return `false` so `grep-searcher` handles them natively.
/// - Valid UTF-8 prefixes (including truncated multi-byte sequences when `!complete`) return `false`.
/// - Binary files with NUL bytes (for ASCII-compatible fallbacks, or decoded NULs for UTF-16)
///   and inputs with invalid sequences under `fallback` return `false`.
pub(crate) fn probe_needs_fallback(
    probe: &[u8],
    complete: bool,
    fallback: &'static Encoding,
    text_mode: bool,
) -> bool {
    if probe.is_empty() || fallback == UTF_8 || has_bom(probe).is_some() {
        return false;
    }
    let utf16 = is_utf16_encoding(fallback);
    if !utf16 {
        if is_valid_utf8_prefix(probe, complete) {
            return false;
        }
        if !text_mode && memchr::memchr(0, probe).is_some() {
            return false;
        }
    } else if memchr::memchr(0, probe).is_none() && is_valid_utf8_prefix(probe, complete) {
        // Pure UTF-8 without NUL bytes should stay UTF-8, while BOM-less ASCII UTF-16LE/BE
        // contains NUL bytes and must proceed to UTF-16 validation.
        return false;
    }

    let mut decoder = fallback.new_decoder_without_bom_handling();
    let mut src = probe;
    let mut scratch = String::with_capacity(probe.len().clamp(16, 8192));
    loop {
        scratch.clear();
        let (res, read) = decoder.decode_to_string_without_replacement(src, &mut scratch, complete);
        if !text_mode && utf16 && memchr::memchr(0, scratch.as_bytes()).is_some() {
            return false;
        }
        src = &src[read..];
        match res {
            DecoderResult::InputEmpty => return true,
            DecoderResult::OutputFull => {
                if read == 0 {
                    return false;
                }
            }
            DecoderResult::Malformed(_, _) => return false,
        }
    }
}

fn read_up_to<R: Read>(reader: &mut R, buf: &mut [u8]) -> io::Result<usize> {
    let mut total = 0;
    while total < buf.len() {
        match reader.read(&mut buf[total..]) {
            Ok(0) => break,
            Ok(n) => total += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(total)
}

/// Probes the first `FALLBACK_PROBE_BYTES` of `path` to decide whether fallback transcoding applies.
pub(crate) fn file_needs_fallback(
    path: &Path,
    fallback: &'static Encoding,
    text_mode: bool,
) -> bool {
    let Ok(mut file) = File::open(path) else {
        return false;
    };
    let mut buf = vec![0u8; FALLBACK_PROBE_BYTES + 1];
    let Ok(n) = read_up_to(&mut file, &mut buf) else {
        return false;
    };
    let complete = n <= FALLBACK_PROBE_BYTES;
    let probe = &buf[..n.min(FALLBACK_PROBE_BYTES)];
    probe_needs_fallback(probe, complete, fallback, text_mode)
}

struct LinePlan {
    active_enc: Option<&'static Encoding>,
    bom_skip: usize,
    skip_binary: bool,
}

fn plan_line_decoding(
    probe: &[u8],
    complete: bool,
    mode: EncodingMode,
    fallback: Option<&'static Encoding>,
    text_mode: bool,
) -> LinePlan {
    match mode {
        EncodingMode::None => LinePlan {
            active_enc: None,
            bom_skip: 0,
            skip_binary: !text_mode && memchr::memchr(0, probe).is_some(),
        },
        EncodingMode::Explicit(enc) => {
            let bom_skip = if (enc == UTF_16LE && probe.starts_with(&[0xFF, 0xFE]))
                || (enc == UTF_16BE && probe.starts_with(&[0xFE, 0xFF]))
            {
                2
            } else if enc == UTF_8 && probe.starts_with(&[0xEF, 0xBB, 0xBF]) {
                3
            } else {
                0
            };
            let body_probe = &probe[bom_skip..];
            if enc == UTF_8 {
                LinePlan {
                    active_enc: None,
                    bom_skip,
                    skip_binary: !text_mode && memchr::memchr(0, body_probe).is_some(),
                }
            } else {
                let skip_binary =
                    !text_mode && !is_utf16_encoding(enc) && memchr::memchr(0, body_probe).is_some();
                LinePlan {
                    active_enc: Some(enc),
                    bom_skip,
                    skip_binary,
                }
            }
        }
        EncodingMode::Auto => {
            if probe.starts_with(&[0xFF, 0xFE]) {
                return LinePlan {
                    active_enc: Some(UTF_16LE),
                    bom_skip: 2,
                    skip_binary: false,
                };
            }
            if probe.starts_with(&[0xFE, 0xFF]) {
                return LinePlan {
                    active_enc: Some(UTF_16BE),
                    bom_skip: 2,
                    skip_binary: false,
                };
            }
            if probe.starts_with(&[0xEF, 0xBB, 0xBF]) {
                return LinePlan {
                    active_enc: None,
                    bom_skip: 3,
                    skip_binary: !text_mode && memchr::memchr(0, &probe[3..]).is_some(),
                };
            }
            if let Some(fb) = fallback {
                if probe_needs_fallback(probe, complete, fb, text_mode) {
                    return LinePlan {
                        active_enc: Some(fb),
                        bom_skip: 0,
                        skip_binary: false,
                    };
                }
            }
            LinePlan {
                active_enc: None,
                bom_skip: 0,
                skip_binary: !text_mode && memchr::memchr(0, probe).is_some(),
            }
        }
    }
}

fn emit_chunk_lines<F>(chunk: &[u8], line_buf: &mut Vec<u8>, on_line: &mut F)
where
    F: FnMut(&[u8]),
{
    let mut start = 0;
    while let Some(pos) = memchr::memchr(b'\n', &chunk[start..]) {
        let end = start + pos;
        let seg = &chunk[start..end];
        if line_buf.is_empty() {
            on_line(seg);
        } else {
            line_buf.extend_from_slice(seg);
            on_line(line_buf);
            line_buf.clear();
        }
        start = end + 1;
    }
    if start < chunk.len() {
        line_buf.extend_from_slice(&chunk[start..]);
    }
}

/// Streams raw lines as UTF-8 bytes from an in-memory slice (zero allocation on plain UTF-8).
pub(crate) fn for_each_decoded_slice_line<F>(
    slice: &[u8],
    mode: EncodingMode,
    fallback: Option<&'static Encoding>,
    text_mode: bool,
    mut on_line: F,
) where
    F: FnMut(&[u8]),
{
    if slice.is_empty() {
        return;
    }
    let probe = &slice[..slice.len().min(FALLBACK_PROBE_BYTES)];
    let plan = plan_line_decoding(probe, slice.len() <= FALLBACK_PROBE_BYTES, mode, fallback, text_mode);
    if plan.skip_binary {
        return;
    }
    let body = &slice[plan.bom_skip..];
    let Some(enc) = plan.active_enc else {
        let mut start = 0;
        while let Some(pos) = memchr::memchr(b'\n', &body[start..]) {
            let end = start + pos;
            on_line(&body[start..end]);
            start = end + 1;
        }
        if start < body.len() {
            on_line(&body[start..]);
        }
        return;
    };

    let mut decoder = enc.new_decoder_without_bom_handling();
    let mut decoded = String::with_capacity(STREAM_CHUNK_BYTES);
    let mut line_buf = Vec::new();
    let mut checked_utf16_bin = text_mode || !is_utf16_encoding(enc);
    for (idx, chunk) in body.chunks(STREAM_CHUNK_BYTES).enumerate() {
        let is_last = (idx + 1) * STREAM_CHUNK_BYTES >= body.len();
        if !feed_decoded_chunk(
            &mut decoder,
            chunk,
            is_last,
            &mut decoded,
            &mut checked_utf16_bin,
            &mut line_buf,
            &mut on_line,
        ) {
            return;
        }
    }
    if !line_buf.is_empty() {
        on_line(&line_buf);
    }
}

/// Streams raw lines as UTF-8 bytes from any `Read` source in bounded 64 KiB chunks.
pub(crate) fn for_each_decoded_line<R: Read, F>(
    mut reader: R,
    mode: EncodingMode,
    fallback: Option<&'static Encoding>,
    text_mode: bool,
    mut on_line: F,
) -> io::Result<()>
where
    F: FnMut(&[u8]),
{
    let mut probe_buf = vec![0u8; FALLBACK_PROBE_BYTES + 1];
    let n = read_up_to(&mut reader, &mut probe_buf)?;
    if n == 0 {
        return Ok(());
    }
    let complete = n <= FALLBACK_PROBE_BYTES;
    let probe = &probe_buf[..n.min(FALLBACK_PROBE_BYTES)];
    let plan = plan_line_decoding(probe, complete, mode, fallback, text_mode);
    if plan.skip_binary {
        return Ok(());
    }

    let first_chunk = &probe_buf[plan.bom_skip..n];
    let mut line_buf = Vec::new();

    if let Some(enc) = plan.active_enc {
        let mut decoder = enc.new_decoder_without_bom_handling();
        let mut decoded = String::with_capacity(STREAM_CHUNK_BYTES);
        let mut checked_utf16_bin = text_mode || !is_utf16_encoding(enc);
        if complete {
            if !feed_decoded_chunk(
                &mut decoder,
                first_chunk,
                true,
                &mut decoded,
                &mut checked_utf16_bin,
                &mut line_buf,
                &mut on_line,
            ) {
                return Ok(());
            }
        } else {
            if !feed_decoded_chunk(
                &mut decoder,
                first_chunk,
                false,
                &mut decoded,
                &mut checked_utf16_bin,
                &mut line_buf,
                &mut on_line,
            ) {
                return Ok(());
            }
            let mut chunk = vec![0u8; STREAM_CHUNK_BYTES];
            loop {
                let m = read_up_to(&mut reader, &mut chunk)?;
                let is_last = m < STREAM_CHUNK_BYTES;
                if !feed_decoded_chunk(
                    &mut decoder,
                    &chunk[..m],
                    is_last,
                    &mut decoded,
                    &mut checked_utf16_bin,
                    &mut line_buf,
                    &mut on_line,
                ) {
                    return Ok(());
                }
                if is_last {
                    break;
                }
            }
        }
    } else {
        emit_chunk_lines(first_chunk, &mut line_buf, &mut on_line);
        if !complete {
            let mut chunk = vec![0u8; STREAM_CHUNK_BYTES];
            loop {
                let m = read_up_to(&mut reader, &mut chunk)?;
                if m == 0 {
                    break;
                }
                emit_chunk_lines(&chunk[..m], &mut line_buf, &mut on_line);
                if m < STREAM_CHUNK_BYTES {
                    break;
                }
            }
        }
    }

    if !line_buf.is_empty() {
        on_line(&line_buf);
    }
    Ok(())
}

fn feed_decoded_chunk<F>(
    decoder: &mut encoding_rs::Decoder,
    chunk: &[u8],
    last: bool,
    decoded: &mut String,
    checked_utf16_bin: &mut bool,
    line_buf: &mut Vec<u8>,
    on_line: &mut F,
) -> bool
where
    F: FnMut(&[u8]),
{
    let mut src = chunk;
    loop {
        decoded.clear();
        let (res, read, _) = decoder.decode_to_string(src, decoded, last);
        if !*checked_utf16_bin && !decoded.is_empty() {
            *checked_utf16_bin = true;
            if memchr::memchr(0, decoded.as_bytes()).is_some() {
                return false;
            }
        }
        if !decoded.is_empty() {
            emit_chunk_lines(decoded.as_bytes(), line_buf, on_line);
        }
        src = &src[read..];
        match res {
            CoderResult::InputEmpty => return true,
            CoderResult::OutputFull => {
                if read == 0 {
                    if decoded.capacity() >= 64 * 1024 {
                        return false;
                    }
                    decoded.reserve(64);
                }
            }
        }
    }
}

fn transliterate_unmappable(ch: char) -> Option<&'static str> {
    match ch {
        '\u{2018}' | '\u{2019}' | '\u{201A}' | '\u{2032}' => Some("'"),
        '\u{201C}' | '\u{201D}' | '\u{201E}' | '\u{2033}' => Some("\""),
        '\u{2010}' | '\u{2011}' | '\u{2013}' | '\u{2212}' => Some("-"),
        '\u{2014}' | '\u{2015}' => Some("--"),
        '\u{2026}' => Some("..."),
        '\u{00A0}' | '\u{2002}'..='\u{200A}' | '\u{202F}' | '\u{205F}' | '\u{3000}' => Some(" "),
        '\u{2022}' => Some("*"),
        '\u{20AC}' => Some("EUR"),
        '\u{2122}' => Some("(TM)"),
        '\u{00A9}' => Some("(C)"),
        '\u{00AE}' => Some("(R)"),
        '\u{00D7}' => Some("x"),
        '\u{00F7}' => Some("/"),
        '\u{2248}' => Some("~="),
        '\u{2260}' => Some("!="),
        '\u{2264}' => Some("<="),
        '\u{2265}' => Some(">="),
        '\u{2190}' => Some("<-"),
        '\u{2192}' => Some("->"),
        _ => None,
    }
}

fn write_encoded_ascii_fallback<W: Write>(
    ascii: &str,
    enc: &mut Encoder,
    out_buf: &mut Vec<u8>,
    writer: &mut W,
) -> Result<(), String> {
    let mut src = ascii;
    loop {
        let (res, read, written) =
            enc.encode_from_utf8_without_replacement(src, out_buf.as_mut_slice(), false);
        if written > 0 {
            writer
                .write_all(&out_buf[..written])
                .map_err(|e| format!("iconv: write error: {e}"))?;
        }
        src = &src[read..];
        match res {
            EncoderResult::InputEmpty => return Ok(()),
            EncoderResult::OutputFull => {
                if read == 0 && written == 0 {
                    out_buf.resize(out_buf.len() * 2, 0);
                }
            }
            EncoderResult::Unmappable(_) => return Ok(()),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_utf8_chunk<W: Write>(
    text: &str,
    to: &'static Encoding,
    encoder: Option<&mut Encoder>,
    discard_unmappable: bool,
    transliterate: bool,
    last: bool,
    out_buf: &mut Vec<u8>,
    writer: &mut W,
) -> Result<(), String> {
    if to == UTF_8 {
        if !text.is_empty() {
            writer
                .write_all(text.as_bytes())
                .map_err(|e| format!("iconv: write error: {e}"))?;
        }
        return Ok(());
    }
    if to == UTF_16LE || to == UTF_16BE {
        if !text.is_empty() {
            out_buf.clear();
            let be = to == UTF_16BE;
            for unit in text.encode_utf16() {
                let pair = if be { unit.to_be_bytes() } else { unit.to_le_bytes() };
                out_buf.extend_from_slice(&pair);
            }
            writer
                .write_all(out_buf)
                .map_err(|e| format!("iconv: write error: {e}"))?;
        }
        return Ok(());
    }

    let Some(enc) = encoder else {
        return Ok(());
    };
    if out_buf.len() < 4096 {
        out_buf.resize(4096, 0);
    }
    let mut src = text;
    loop {
        let (res, read, written) =
            enc.encode_from_utf8_without_replacement(src, out_buf.as_mut_slice(), last);
        if written > 0 {
            writer
                .write_all(&out_buf[..written])
                .map_err(|e| format!("iconv: write error: {e}"))?;
        }
        src = &src[read..];
        match res {
            EncoderResult::InputEmpty => return Ok(()),
            EncoderResult::OutputFull => {
                if read == 0 && written == 0 {
                    out_buf.resize(out_buf.len() * 2, 0);
                }
            }
            EncoderResult::Unmappable(ch) => {
                if transliterate {
                    let mut fw_buf = [0u8; 1];
                    let replacement = if ('\u{FF01}'..='\u{FF5E}').contains(&ch) {
                        fw_buf[0] = (ch as u32 - 0xFF01 + 0x21) as u8;
                        std::str::from_utf8(&fw_buf).ok()
                    } else {
                        transliterate_unmappable(ch)
                    };
                    if let Some(repl) = replacement {
                        write_encoded_ascii_fallback(repl, enc, out_buf, writer)?;
                        continue;
                    }
                    if !discard_unmappable {
                        write_encoded_ascii_fallback("?", enc, out_buf, writer)?;
                        continue;
                    }
                }
                if !discard_unmappable {
                    return Err(format!(
                        "iconv: cannot convert character '{ch}' (U+{:04X}) to {} (use -c to skip)",
                        ch as u32,
                        to.name()
                    ));
                }
            }
        }
    }
}

/// Streams bytes from `reader` through `from -> to` transcoding directly into `writer` in 64 KiB chunks.
///
/// Strips UTF-16LE/UTF-16BE BOMs cleanly while keeping UTF-8 BOM handling consistent across all flags.
pub(crate) fn transcode_reader<R: Read, W: Write>(
    reader: R,
    writer: W,
    from: &'static Encoding,
    to: &'static Encoding,
    discard_unmappable: bool,
) -> Result<(), String> {
    transcode_reader_opts(reader, writer, from, to, discard_unmappable, false)
}

fn transcode_reader_opts<R: Read, W: Write>(
    mut reader: R,
    mut writer: W,
    from: &'static Encoding,
    to: &'static Encoding,
    discard_unmappable: bool,
    transliterate: bool,
) -> Result<(), String> {
    let mut decoder = from.new_decoder_without_bom_handling();
    let mut encoder = (to != UTF_8 && to != UTF_16LE && to != UTF_16BE).then(|| to.new_encoder());
    let mut read_buf = vec![0u8; STREAM_CHUNK_BYTES];
    let mut decoded = String::with_capacity(STREAM_CHUNK_BYTES);
    let mut out_buf = Vec::with_capacity(8192);

    let needs_utf16_bom_check = is_utf16_encoding(from);
    let mut bom_buf = [0u8; 2];
    let mut bom_len = 0usize;
    let mut bom_resolved = !needs_utf16_bom_check;

    let mut decode_piece = |piece: &[u8], is_last: bool| -> Result<(), String> {
        let mut src = piece;
        loop {
            decoded.clear();
            let (res, read) =
                decoder.decode_to_string_without_replacement(src, &mut decoded, is_last);
            if !decoded.is_empty() {
                encode_utf8_chunk(
                    &decoded,
                    to,
                    encoder.as_mut(),
                    discard_unmappable,
                    transliterate,
                    false,
                    &mut out_buf,
                    &mut writer,
                )?;
            }
            src = &src[read..];
            match res {
                DecoderResult::InputEmpty => break,
                DecoderResult::OutputFull => {
                    if read == 0 {
                        if decoded.capacity() >= 64 * 1024 {
                            return Err(format!("iconv: decode buffer stalled for {}", from.name()));
                        }
                        decoded.reserve(64);
                    }
                }
                DecoderResult::Malformed(_, _) => {
                    if !discard_unmappable {
                        return Err(format!(
                            "iconv: invalid byte sequence for {} (use -c to skip)",
                            from.name()
                        ));
                    }
                }
            }
        }
        if is_last {
            encode_utf8_chunk(
                "",
                to,
                encoder.as_mut(),
                discard_unmappable,
                transliterate,
                true,
                &mut out_buf,
                &mut writer,
            )?;
        }
        Ok(())
    };

    loop {
        let n = loop {
            match reader.read(&mut read_buf) {
                Ok(n) => break n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(format!("iconv: read error: {e}")),
            }
        };

        if n == 0 {
            if !bom_resolved && bom_len > 0 {
                let prefix = &bom_buf[..bom_len];
                decode_piece(prefix, true)?;
            } else {
                decode_piece(&[], true)?;
            }
            break;
        }

        let mut slice = &read_buf[..n];
        if !bom_resolved {
            let take = (2 - bom_len).min(slice.len());
            bom_buf[bom_len..bom_len + take].copy_from_slice(&slice[..take]);
            bom_len += take;
            slice = &slice[take..];
            if bom_len == 2 {
                bom_resolved = true;
                let matches_bom = (from == UTF_16LE && bom_buf == [0xFF, 0xFE])
                    || (from == UTF_16BE && bom_buf == [0xFE, 0xFF]);
                if !matches_bom {
                    decode_piece(&bom_buf, false)?;
                }
            } else {
                continue;
            }
        }

        if !slice.is_empty() {
            decode_piece(slice, false)?;
        }
    }

    Ok(())
}

/// Converts raw bytes in memory via the streaming transcoder (used by unit tests).
#[cfg(test)]
pub(crate) fn convert_bytes(
    bytes: &[u8],
    from: &'static Encoding,
    to: &'static Encoding,
    discard_unmappable: bool,
) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(bytes.len());
    transcode_reader(io::Cursor::new(bytes), &mut out, from, to, discard_unmappable)?;
    Ok(out)
}

fn is_raw_dir_suffix(raw: &str) -> bool {
    raw.ends_with('/')
        || raw.ends_with('\\')
        || raw.ends_with("/.")
        || raw.ends_with("\\.")
        || raw.ends_with("/..")
        || raw.ends_with("\\..")
}

#[derive(Clone)]
pub struct IconvCommand {
    pub(crate) ctx: ExecCtx,
}

impl ShellCommand for IconvCommand {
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
                run_iconv_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) const ICONV_SPECS: &[FlagSpec] = &[
    FlagSpec::str("from_code", Some('f'), Some("from-code")),
    FlagSpec::str("to_code", Some('t'), Some("to-code")),
    FlagSpec::str("output", Some('o'), Some("output")),
    FlagSpec::flag("discard", Some('c'), None),
    FlagSpec::flag("list", Some('l'), Some("list")),
];

pub(crate) fn run_iconv_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let parsed = match PosixArgParser::parse("iconv", ICONV_SPECS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(e) => {
            let _ = stderr.write_line(&e);
            return 2;
        }
    };
    let from_label = parsed.last_str("from_code").unwrap_or("utf-8").to_string();
    let to_label = parsed.last_str("to_code").unwrap_or("utf-8").to_string();
    let discard_unmappable = parsed.has("discard");
    let list_mode = parsed.has("list");
    let output_path: Option<String> = parsed.last_str("output").map(str::to_string);
    let files: Vec<String> = parsed.into_positionals();

    if list_mode {
        let supported = "utf-8\nutf-16le\nutf-16be\nshift_jis (cp932, ms932, sjis)\neuc-jp\ngbk (cp936, gb2312)\ngb18030\nbig5 (cp950)\neuc-kr (cp949)\nwindows-1252 (cp1252, latin1 via WHATWG)\n";
        let _ = stdout.write_all(supported.as_bytes());
        return 0;
    }

    let (_, from_flags) = split_encoding_suffixes(&from_label);
    let (_, to_flags) = split_encoding_suffixes(&to_label);
    let effective_discard = discard_unmappable || to_flags.ignore || from_flags.ignore;
    let transliterate = to_flags.translit;

    let from_enc = match resolve_concrete_encoding(&from_label) {
        Ok(enc) => enc,
        Err(e) => {
            let _ = stderr.write_line(&format!("iconv: {e}"));
            return 1;
        }
    };
    let to_enc = match resolve_concrete_encoding(&to_label) {
        Ok(enc) => enc,
        Err(e) => {
            let _ = stderr.write_line(&format!("iconv: {e}"));
            return 1;
        }
    };

    let out_resolved = if let Some(ref out_arg) = output_path {
        if out_arg.is_empty() {
            let _ = stderr.write_line("iconv: -o requires a non-empty file path");
            return 1;
        }
        match ctx.resolve_path(cwd, out_arg, PathAccess::Write) {
            Ok(p) => {
                if is_raw_dir_suffix(out_arg) {
                    let _ = stderr.write_line(&format!("iconv: {out_arg}: target is a directory"));
                    return 1;
                }
                Some(p)
            }
            Err(e) => {
                let _ = stderr.write_line(&format!("iconv: {e}"));
                return 1;
            }
        }
    } else {
        None
    };

    let run_inputs = |writer: &mut dyn Write| -> Result<(), String> {
        let mut transcode = |rdr: Box<dyn Read>| -> Result<(), String> {
            if transliterate {
                transcode_reader_opts(rdr, &mut *writer, from_enc, to_enc, effective_discard, true)
            } else {
                transcode_reader(rdr, &mut *writer, from_enc, to_enc, effective_discard)
            }
        };
        if files.is_empty() {
            return transcode(Box::new(PipeReaderAdapter(stdin.clone())));
        }
        for f in &files {
            if f == "-" {
                transcode(Box::new(PipeReaderAdapter(stdin.clone())))?;
            } else {
                let resolved = ctx.resolve_path(cwd, f, PathAccess::Read)?;
                let file = File::open(&resolved).map_err(|e| format!("iconv: {f}: {e}"))?;
                transcode(Box::new(file))?;
            }
        }
        Ok(())
    };

    if let Some(out_path) = out_resolved {
        let out_arg = output_path.as_deref().unwrap_or("");
        let mut atomic_file =
            match SafeAtomicFile::create(&out_path, ctx.root.as_deref(), true) {
                Ok(f) => f,
                Err(e) => {
                    let _ = stderr.write_line(&format!("iconv: {out_arg}: {e}"));
                    return 1;
                }
            };
        let res = {
            let writer = match atomic_file.writer_mut() {
                Ok(w) => w,
                Err(e) => {
                    let _ = stderr.write_line(&format!("iconv: {out_arg}: {e}"));
                    return 1;
                }
            };
            run_inputs(writer)
        };
        if let Err(e) = res {
            // `atomic_file` drops without `commit()`, removing the temp file and leaving `out_path` intact.
            let _ = stderr.write_line(&e);
            return 1;
        }
        if let Err(e) = atomic_file.commit() {
            let _ = stderr.write_line(&format!("iconv: {out_arg}: {e}"));
            return 1;
        }
        0
    } else {
        let mut buffered = BufWriter::with_capacity(STREAM_CHUNK_BYTES, PipeWriterAdapter(stdout));
        if let Err(e) = run_inputs(&mut buffered) {
            let _ = buffered.flush();
            let _ = stderr.write_line(&e);
            return 1;
        }
        if let Err(e) = buffered.flush() {
            let _ = stderr.write_line(&format!("iconv: write error: {e}"));
            return 1;
        }
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_encoding_handles_common_aliases_and_rejects_unknown() {
        assert_eq!(resolve_encoding_mode("auto").unwrap(), EncodingMode::Auto);
        assert_eq!(resolve_encoding_mode("none").unwrap(), EncodingMode::None);
        assert_eq!(
            resolve_encoding_mode("cp932").unwrap(),
            EncodingMode::Explicit(encoding_rs::SHIFT_JIS)
        );
        assert_eq!(
            resolve_encoding_mode("Shift_JIS").unwrap(),
            EncodingMode::Explicit(encoding_rs::SHIFT_JIS)
        );
        assert_eq!(
            resolve_encoding_mode("sjis").unwrap(),
            EncodingMode::Explicit(encoding_rs::SHIFT_JIS)
        );
        assert_eq!(
            resolve_encoding_mode("gbk").unwrap(),
            EncodingMode::Explicit(encoding_rs::GBK)
        );
        assert_eq!(
            resolve_encoding_mode("cp936").unwrap(),
            EncodingMode::Explicit(encoding_rs::GBK)
        );
        assert_eq!(
            resolve_encoding_mode("utf-16le").unwrap(),
            EncodingMode::Explicit(UTF_16LE)
        );
        assert!(resolve_encoding_mode("not-a-real-charset").is_err());
        assert!(resolve_concrete_encoding("auto").is_err());
        assert!(resolve_concrete_encoding("none").is_err());
    }

    #[test]
    fn resolve_encoding_rejects_replacement_label() {
        assert!(resolve_encoding_mode("replacement").is_err());
        assert!(resolve_encoding_mode("iso-2022-kr").is_err());
        assert!(resolve_concrete_encoding("replacement").is_err());
        assert_eq!(to_grep_encoding(UTF_8), None);
        assert!(to_grep_encoding(encoding_rs::SHIFT_JIS).is_some());
    }

    #[test]
    fn convert_bytes_roundtrips_cp932_and_utf16le() {
        let sample = "こんにちは世界\n確定申告テスト\n";
        let sjis =
            convert_bytes(sample.as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).unwrap();
        assert!(std::str::from_utf8(&sjis).is_err());
        let back = convert_bytes(&sjis, encoding_rs::SHIFT_JIS, UTF_8, false).unwrap();
        assert_eq!(String::from_utf8(back).unwrap(), sample);

        let u16le = convert_bytes(sample.as_bytes(), UTF_8, UTF_16LE, false).unwrap();
        let back_u16 = convert_bytes(&u16le, UTF_16LE, UTF_8, false).unwrap();
        assert_eq!(String::from_utf8(back_u16).unwrap(), sample);
    }

    #[test]
    fn convert_bytes_respects_discard_unmappable_and_invalid_input() {
        let with_emoji = "日本語🎉OK";
        assert!(convert_bytes(with_emoji.as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).is_err());
        let sjis =
            convert_bytes(with_emoji.as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, true).unwrap();
        let back = convert_bytes(&sjis, encoding_rs::SHIFT_JIS, UTF_8, false).unwrap();
        assert_eq!(String::from_utf8(back).unwrap(), "日本語OK");

        // Invalid UTF-8 input is rejected strictly and skipped with -c
        let bad_utf8 = b"hello\xFFworld";
        assert!(convert_bytes(bad_utf8, UTF_8, UTF_8, false).is_err());
        let cleaned = convert_bytes(bad_utf8, UTF_8, UTF_8, true).unwrap();
        assert_eq!(String::from_utf8(cleaned).unwrap(), "helloworld");
    }

    #[test]
    fn probe_needs_fallback_handles_utf8_binary_and_utf16_bom() {
        let utf8 = "通常のUTF-8テキスト".as_bytes();
        assert!(!probe_needs_fallback(utf8, true, encoding_rs::SHIFT_JIS, false));

        let sjis = convert_bytes("確定申告".as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).unwrap();
        assert!(probe_needs_fallback(&sjis, true, encoding_rs::SHIFT_JIS, false));

        // Binary with NUL is skipped in fallback mode
        let mut bin = vec![0x89, 0x50, 0x4E, 0x47, 0x00];
        bin.extend_from_slice(&sjis);
        assert!(!probe_needs_fallback(&bin, true, encoding_rs::SHIFT_JIS, false));

        // Non-NUL invalid Shift_JIS bytes (0xFD, 0xFE, 0xFF) are not decoded into garbage
        let garbage = [0xFD, 0xFE, 0xFF, 0x80];
        assert!(!probe_needs_fallback(&garbage, true, encoding_rs::SHIFT_JIS, false));

        // UTF-16LE with BOM is handled natively by SearcherBuilder::bom_sniffing(true)
        let mut bom_u16 = vec![0xFF, 0xFE];
        bom_u16.extend_from_slice(&convert_bytes("テスト".as_bytes(), UTF_8, UTF_16LE, false).unwrap());
        assert!(!probe_needs_fallback(&bom_u16, true, UTF_16LE, false));

        // Unified line decoder handles UTF-16LE BOM in both Auto and Explicit modes
        let mut lines = Vec::new();
        for_each_decoded_slice_line(&bom_u16, EncodingMode::Auto, None, false, |l| {
            lines.push(String::from_utf8_lossy(l).into_owned())
        });
        assert_eq!(lines, vec!["テスト"]);
    }

    #[test]
    fn probe_needs_fallback_handles_truncated_utf8_and_cp932_boundaries() {
        // 4-byte UTF-8 emoji '😀' = F0 9F 98 80, truncated after 3 bytes at 64 KiB boundary (`complete = false`).
        // Notice 0xF0 is also invalid in Shift_JIS (> 0xEF), testing both boundary and EOF handling.
        let mut trunc_utf8 = b"ascii ".to_vec();
        trunc_utf8.extend_from_slice(&[0xF0, 0x9F, 0x98]);
        assert!(!probe_needs_fallback(&trunc_utf8, false, encoding_rs::SHIFT_JIS, false));
        assert!(!probe_needs_fallback(&trunc_utf8, true, encoding_rs::SHIFT_JIS, false));

        // CP932 char '確' = 8A 6D, truncated after lead byte 0x8A when `!complete`
        let sjis = convert_bytes("確定申告".as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).unwrap();
        let truncated_sjis = &sjis[..sjis.len() - 1];
        assert!(probe_needs_fallback(
            truncated_sjis,
            false,
            encoding_rs::SHIFT_JIS,
            false
        ));
        // At EOF (`complete = true`), truncated SJIS is malformed so probe rejects it.
        assert!(!probe_needs_fallback(
            truncated_sjis,
            true,
            encoding_rs::SHIFT_JIS,
            false
        ));
    }

    #[test]
    fn iconv_utf8_bom_consistent_and_in_place_safe() {
        // UTF-8 BOM is preserved consistently whether -c is false or true
        let mut bom_utf8 = vec![0xEF, 0xBB, 0xBF];
        bom_utf8.extend_from_slice(b"hello\n");
        let strict = convert_bytes(&bom_utf8, UTF_8, UTF_8, false).unwrap();
        let discard = convert_bytes(&bom_utf8, UTF_8, UTF_8, true).unwrap();
        assert_eq!(strict, bom_utf8);
        assert_eq!(discard, bom_utf8);

        // UTF-16LE BOM is stripped even across tiny 1-byte reads
        struct OneByteReader<'a>(&'a [u8]);
        impl Read for OneByteReader<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                if self.0.is_empty() || buf.is_empty() {
                    return Ok(0);
                }
                buf[0] = self.0[0];
                self.0 = &self.0[1..];
                Ok(1)
            }
        }
        let mut u16_bom = vec![0xFF, 0xFE];
        u16_bom.extend_from_slice(&convert_bytes("テスト".as_bytes(), UTF_8, UTF_16LE, false).unwrap());
        let mut out = Vec::new();
        transcode_reader(OneByteReader(&u16_bom), &mut out, UTF_16LE, UTF_8, false).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), "テスト");
    }

    #[test]
    fn probe_needs_fallback_handles_tiny_1_to_3_byte_non_utf8_without_hanging() {
        // [P0-11] 2-byte CP932 "漢" ([0x8A, 0xBF]) expands to 3-byte UTF-8; previously spun forever.
        let sjis_kanji = convert_bytes("漢".as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).unwrap();
        assert_eq!(sjis_kanji.len(), 2);
        assert!(probe_needs_fallback(&sjis_kanji, true, encoding_rs::SHIFT_JIS, false));
        assert!(probe_needs_fallback(&sjis_kanji, false, encoding_rs::SHIFT_JIS, false));

        // 1-byte truncated Shift_JIS lead byte and 3-byte Shift_JIS ("漢a")
        assert!(!probe_needs_fallback(&[0x8A], true, encoding_rs::SHIFT_JIS, false));
        assert!(probe_needs_fallback(&[0x8A], false, encoding_rs::SHIFT_JIS, false));
        let sjis_3 = [sjis_kanji[0], sjis_kanji[1], b'a'];
        assert!(probe_needs_fallback(&sjis_3, true, encoding_rs::SHIFT_JIS, false));

        // GBK / EUC-KR / EUC-JP 2-byte single-char probes
        let gbk_char = convert_bytes("汉".as_bytes(), UTF_8, encoding_rs::GBK, false).unwrap();
        assert_eq!(gbk_char.len(), 2);
        assert!(probe_needs_fallback(&gbk_char, true, encoding_rs::GBK, false));
    }

    #[test]
    fn probe_needs_fallback_handles_bomless_ascii_utf16le_and_utf16be() {
        // [P1] BOM-less ASCII UTF-16LE/BE contains NUL bytes (which are valid UTF-8!)
        // and must be recognized as UTF-16 while plain UTF-8 remains UTF-8.
        let ascii_u16le = convert_bytes(b"hello\nworld\n", UTF_8, UTF_16LE, false).unwrap();
        assert!(probe_needs_fallback(&ascii_u16le, true, UTF_16LE, false));

        let ascii_u16be = convert_bytes(b"hello\nworld\n", UTF_8, UTF_16BE, false).unwrap();
        assert!(probe_needs_fallback(&ascii_u16be, true, UTF_16BE, false));

        // Pure UTF-8 ASCII/CJK without NUL bytes must NOT be misidentified as BOM-less UTF-16
        assert!(!probe_needs_fallback(b"utf8_needle\n", true, UTF_16LE, false));
        assert!(!probe_needs_fallback("日本語テスト\n".as_bytes(), true, UTF_16LE, false));

        // Binary containing embedded UTF-16 NUL (0x0000) is still rejected when !text_mode
        let bin_u16 = [b'a', 0x00, 0x00, 0x00, b'b', 0x00];
        assert!(!probe_needs_fallback(&bin_u16, true, UTF_16LE, false));
        assert!(probe_needs_fallback(&bin_u16, true, UTF_16LE, true));

        // End-to-end line decoding on BOM-less ASCII UTF-16LE and UTF-16BE
        let mut lines_le = Vec::new();
        for_each_decoded_slice_line(&ascii_u16le, EncodingMode::Auto, Some(UTF_16LE), false, |l| {
            lines_le.push(String::from_utf8_lossy(l).into_owned())
        });
        assert_eq!(lines_le, vec!["hello", "world"]);

        let mut lines_be = Vec::new();
        for_each_decoded_line(
            io::Cursor::new(&ascii_u16be),
            EncodingMode::Auto,
            Some(UTF_16BE),
            false,
            |l| lines_be.push(String::from_utf8_lossy(l).into_owned()),
        )
        .unwrap();
        assert_eq!(lines_be, vec!["hello", "world"]);
    }

    #[test]
    fn fallback_encoding_respects_explicit_env_map_absence() {
        // [P1] When Some(env_map) is passed without FASTSH_FALLBACK_ENCODING (e.g. after
        // `unset` or `env -i`), host process FASTSH_FALLBACK_ENCODING must NOT be resurrected.
        let empty: HashMap<OsString, OsString> = HashMap::new();
        assert_eq!(fallback_encoding_from_env_with_host(Some(&empty), Some("cp932")), None);
        assert_eq!(
            fallback_encoding_from_env_with_host(None, Some("cp932")),
            Some(encoding_rs::SHIFT_JIS)
        );

        let mut with_unset_val: HashMap<OsString, OsString> = HashMap::new();
        with_unset_val.insert(OsString::from("FASTSH_FALLBACK_ENCODING"), OsString::from(""));
        assert_eq!(
            fallback_encoding_from_env_with_host(Some(&with_unset_val), Some("cp932")),
            None
        );

        let mut with_gbk: HashMap<OsString, OsString> = HashMap::new();
        with_gbk.insert(OsString::from("fastsh_fallback_encoding"), OsString::from("gbk"));
        assert_eq!(
            fallback_encoding_from_env_with_host(Some(&with_gbk), Some("cp932")),
            Some(encoding_rs::GBK)
        );
    }

    #[test]
    fn search_fallback_uses_system_codepage_only_when_unset() {
        let sjis = Some(encoding_rs::SHIFT_JIS);
        assert_eq!(fallback_encoding_with_system(FallbackPreference::Unset, sjis), sjis);
        assert_eq!(fallback_encoding_with_system(FallbackPreference::Unset, None), None);
        assert_eq!(
            fallback_encoding_with_system(FallbackPreference::Explicit(encoding_rs::GBK), sjis),
            Some(encoding_rs::GBK)
        );
        assert_eq!(fallback_encoding_with_system(FallbackPreference::Disabled, sjis), None);
    }

    #[test]
    fn decoded_lines_preserve_empty_lines_symmetrically_for_lf_and_crlf() {
        // [P1] Empty lines must be emitted identically for LF and CRLF across both slice and reader paths.
        let lf = b"alpha\n\nbeta\n";
        let crlf = b"alpha\r\n\r\nbeta\r\n";

        let collect_slice = |bytes: &[u8], mode: EncodingMode, fb: Option<&'static Encoding>| {
            let mut out = Vec::new();
            for_each_decoded_slice_line(bytes, mode, fb, false, |l| {
                let trimmed = l.strip_suffix(b"\r").unwrap_or(l);
                out.push(String::from_utf8_lossy(trimmed).into_owned());
            });
            out
        };
        let collect_reader = |bytes: &[u8], mode: EncodingMode, fb: Option<&'static Encoding>| {
            let mut out = Vec::new();
            for_each_decoded_line(io::Cursor::new(bytes), mode, fb, false, |l| {
                let trimmed = l.strip_suffix(b"\r").unwrap_or(l);
                out.push(String::from_utf8_lossy(trimmed).into_owned());
            })
            .unwrap();
            out
        };

        assert_eq!(collect_slice(lf, EncodingMode::Auto, None), vec!["alpha", "", "beta"]);
        assert_eq!(collect_slice(crlf, EncodingMode::Auto, None), vec!["alpha", "", "beta"]);
        assert_eq!(collect_reader(lf, EncodingMode::Auto, None), vec!["alpha", "", "beta"]);
        assert_eq!(collect_reader(crlf, EncodingMode::Auto, None), vec!["alpha", "", "beta"]);

        // Single empty line & completely empty input
        assert_eq!(collect_slice(b"\n", EncodingMode::Auto, None), vec![""]);
        assert_eq!(collect_slice(b"\r\n", EncodingMode::Auto, None), vec![""]);
        assert_eq!(collect_reader(b"\n", EncodingMode::Auto, None), vec![""]);
        assert_eq!(collect_reader(b"\r\n", EncodingMode::Auto, None), vec![""]);
        assert!(collect_slice(b"", EncodingMode::Auto, None).is_empty());
        assert!(collect_reader(b"", EncodingMode::Auto, None).is_empty());

        // Transcoded UTF-16LE LF vs CRLF symmetry
        let u16_lf = convert_bytes(lf, UTF_8, UTF_16LE, false).unwrap();
        let u16_crlf = convert_bytes(crlf, UTF_8, UTF_16LE, false).unwrap();
        assert_eq!(
            collect_slice(&u16_lf, EncodingMode::Explicit(UTF_16LE), None),
            vec!["alpha", "", "beta"]
        );
        assert_eq!(
            collect_slice(&u16_crlf, EncodingMode::Explicit(UTF_16LE), None),
            vec!["alpha", "", "beta"]
        );
        assert_eq!(
            collect_reader(&u16_lf, EncodingMode::Explicit(UTF_16LE), None),
            vec!["alpha", "", "beta"]
        );
        assert_eq!(
            collect_reader(&u16_crlf, EncodingMode::Explicit(UTF_16LE), None),
            vec!["alpha", "", "beta"]
        );
    }

    #[test]
    fn resolve_encoding_supports_ignore_and_translit_suffixes() {
        assert_eq!(
            resolve_encoding_mode("cp932//IGNORE").unwrap(),
            EncodingMode::Explicit(encoding_rs::SHIFT_JIS)
        );
        assert_eq!(
            resolve_encoding_mode("UTF-8//translit").unwrap(),
            EncodingMode::Explicit(UTF_8)
        );
        assert_eq!(
            resolve_concrete_encoding("gbk//TRANSLIT//IGNORE").unwrap(),
            encoding_rs::GBK
        );
        assert!(resolve_encoding_mode("//IGNORE").is_err());
        assert!(resolve_encoding_mode("cp932//UNKNOWN").is_err());
        assert!(resolve_concrete_encoding("auto//IGNORE").is_err());
    }

    #[tokio::test]
    async fn iconv_safe_atomic_and_suffixes_and_rg_regressions() {
        let base = std::env::temp_dir().join(format!(
            "fastsh_track_a_enc_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("sub")).unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        // 1. [P0-11] 2-byte CP932 "漢" file does not hang rg under fallback encoding
        let kanji_sjis = convert_bytes("漢".as_bytes(), UTF_8, encoding_rs::SHIFT_JIS, false).unwrap();
        std::fs::write(base.join("kanji.txt"), &kanji_sjis).unwrap();
        let r_kanji = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=cp932 rg '漢' kanji.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_kanji.exit_code, 0, "stderr: {}", r_kanji.stderr);
        assert!(r_kanji.stdout.contains('漢'), "stdout: {}", r_kanji.stdout);

        // 2. [P0-5/P0-8] `iconv -o .` and directory targets fail before transcoding & never escape --root
        let r_dot_root = crate::shell::run_command_with_root(
            "iconv -f cp932 -t utf-8 kanji.txt -o .",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_ne!(r_dot_root.exit_code, 0);
        assert!(
            !base.parent().unwrap().join(format!("{}.tmp", base.file_name().unwrap().to_string_lossy())).exists(),
            "must not escape --root"
        );

        let r_dir = crate::shell::run_command_with_root(
            "iconv -f cp932 -t utf-8 kanji.txt -o sub",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_ne!(r_dir.exit_code, 0);

        let r_newdir_slash = crate::shell::run_command_with_root(
            "iconv -f cp932 -t utf-8 kanji.txt -o nonexistent_dir/",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_ne!(r_newdir_slash.exit_code, 0);
        assert!(!base.join("nonexistent_dir").exists());

        // Failed transcoding preserves pre-existing -o destination and leaves zero .tmp. files
        let keep_path = base.join("keep.txt");
        std::fs::write(&keep_path, b"PRESERVE_ME\n").unwrap();
        std::fs::write(base.join("emoji.txt"), "日本語🎉OK\n").unwrap();
        let r_fail_preserve = crate::shell::run_command_with_root(
            "iconv -f utf-8 -t cp932 emoji.txt -o keep.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_ne!(r_fail_preserve.exit_code, 0);
        assert_eq!(std::fs::read(&keep_path).unwrap(), b"PRESERVE_ME\n");
        let has_tmp = std::fs::read_dir(&base)
            .unwrap()
            .flatten()
            .any(|e| e.file_name().to_string_lossy().contains(".tmp."));
        assert!(!has_tmp, "no leftover .tmp. files allowed after failed iconv");

        // 3. [P1] `//IGNORE` and `//TRANSLIT` target suffixes
        let r_ignore = crate::shell::run_command_with_root(
            "iconv -f utf-8 -t cp932//IGNORE emoji.txt -o ignored.sjis",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_ignore.exit_code, 0, "stderr: {}", r_ignore.stderr);
        let back_ign = convert_bytes(
            &std::fs::read(base.join("ignored.sjis")).unwrap(),
            encoding_rs::SHIFT_JIS,
            UTF_8,
            false,
        )
        .unwrap();
        assert_eq!(String::from_utf8(back_ign).unwrap(), "日本語OK\n");

        std::fs::write(base.join("translit_in.txt"), "hi\u{2192}\u{2260}\u{FF21}🎉!\n").unwrap();
        let r_translit = crate::shell::run_command_with_root(
            "iconv -f utf-8 --to-code=windows-1252//TRANSLIT translit_in.txt -o translit.out",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_translit.exit_code, 0, "stderr: {}", r_translit.stderr);
        assert_eq!(
            std::fs::read(base.join("translit.out")).unwrap(),
            b"hi->!=A?!\n"
        );

        // 4. [P1] BOM-less ASCII UTF-16LE search
        let u16_nobom = convert_bytes(b"alpha\nbomless_u16_hit\n", UTF_8, UTF_16LE, false).unwrap();
        std::fs::write(base.join("nobom_u16le.txt"), &u16_nobom).unwrap();
        let r_nobom = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=utf-16le rg 'bomless_u16_hit' nobom_u16le.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_nobom.exit_code, 0, "stderr: {}", r_nobom.stderr);
        assert!(r_nobom.stdout.contains("bomless_u16_hit"), "stdout: {}", r_nobom.stdout);

        // 5. [P1] `unset FASTSH_FALLBACK_ENCODING` is respected by `rg`: the inline cp932 is
        //    dropped and only the host's system code page fallback applies.
        let r_unset = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=cp932; unset FASTSH_FALLBACK_ENCODING; rg '漢' kanji.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        let expected_unset = if system_console_encoding() == Some(encoding_rs::SHIFT_JIS) {
            0
        } else {
            1
        };
        assert_eq!(
            r_unset.exit_code, expected_unset,
            "unset must fall back to the system code page only"
        );

        // `FASTSH_FALLBACK_ENCODING=none` still disables the system code page fallback.
        let r_none = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=none rg '漢' kanji.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_none.exit_code, 1, "none must disable fallback encoding");

        // 6. [P1] `rg --counts -e '^$'` on LF vs CRLF stdin
        std::fs::write(base.join("lf.txt"), b"a\n\nb\n").unwrap();
        std::fs::write(base.join("crlf.txt"), b"a\r\n\r\nb\r\n").unwrap();
        let r_cnt_lf = crate::shell::run_command_with_root(
            "cat lf.txt | rg --counts -e '^$'",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        let r_cnt_crlf = crate::shell::run_command_with_root(
            "cat crlf.txt | rg --counts -e '^$'",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_cnt_lf.stdout, "^$\t1\n");
        assert_eq!(r_cnt_crlf.stdout, "^$\t1\n");

        // 7. PosixArgParser flag clusters and --from-code=/--to-code=/--output=/--list
        let r_cf = crate::shell::run_command_with_root(
            "iconv -cf utf-8 -t cp932 --output=cf_out.sjis emoji.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_cf.exit_code, 0, "stderr: {}", r_cf.stderr);
        let back_cf = convert_bytes(
            &std::fs::read(base.join("cf_out.sjis")).unwrap(),
            encoding_rs::SHIFT_JIS,
            UTF_8,
            false,
        )
        .unwrap();
        assert_eq!(String::from_utf8(back_cf).unwrap(), "日本語OK\n");

        let r_list = crate::shell::run_command("iconv --list", Some(&cwd_str), Some(5000))
            .await
            .unwrap();
        assert_eq!(r_list.exit_code, 0);
        assert!(r_list.stdout.contains("shift_jis"));

        let r_bad = crate::shell::run_command_with_root(
            "iconv --unknown-flag",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_bad.exit_code, 2);
        assert!(r_bad.stderr.contains("unsupported flag '--unknown-flag'"));

        crate::workspace_cache::global().unwatch_root(&base);
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn windows_codepage_detection_and_smart_decoding_cover_cjk_western_and_large_ascii_prefix() {
        // CJK consoles, detached MCP stdio (console_cp == 0), and UTF-8 WT consoles on CJK Windows
        assert_eq!(detect_windows_codepage_encoding(936, 936, 936), Some(encoding_rs::GBK));
        assert_eq!(detect_windows_codepage_encoding(0, 936, 936), Some(encoding_rs::GBK));
        assert_eq!(detect_windows_codepage_encoding(65001, 936, 936), Some(encoding_rs::GBK));
        assert_eq!(detect_windows_codepage_encoding(932, 932, 932), Some(encoding_rs::SHIFT_JIS));
        assert_eq!(detect_windows_codepage_encoding(0, 949, 949), Some(encoding_rs::EUC_KR));
        assert_eq!(detect_windows_codepage_encoding(0, 950, 950), Some(encoding_rs::BIG5));
        assert_eq!(detect_windows_codepage_encoding(0, 866, 1251), Some(encoding_rs::IBM866));

        // Western CP437/65001 hosts do NOT blindly guess Windows-1252 unless console_cp == 1252
        assert_eq!(detect_windows_codepage_encoding(0, 437, 1252), None);
        assert_eq!(detect_windows_codepage_encoding(65001, 437, 1252), None);
        assert_eq!(detect_windows_codepage_encoding(437, 437, 1252), None);
        assert_eq!(
            detect_windows_codepage_encoding(1252, 437, 1252),
            Some(encoding_rs::WINDOWS_1252)
        );

        let gbk = convert_bytes("中文测试内容\r\n".as_bytes(), UTF_8, encoding_rs::GBK, false)
            .unwrap();
        // Simulated CP936 console recovers text with zero replacements.
        let auto_ok = decode_bytes_with_system_fallback(
            &gbk,
            FallbackPreference::Unset,
            Some(encoding_rs::GBK),
        );
        assert_eq!(auto_ok.text, "中文测试内容\r\n");
        assert_eq!(auto_ok.invalid_sequences, 0);

        // > 64 KiB ASCII prefix followed by GBK still probes the non-UTF-8 region cleanly.
        let mut big_gbk = vec![b'a'; FALLBACK_PROBE_BYTES + 256];
        big_gbk.extend_from_slice(&gbk);
        let big_ok = decode_bytes_with_system_fallback(
            &big_gbk,
            FallbackPreference::Unset,
            Some(encoding_rs::GBK),
        );
        assert!(big_ok.text.ends_with("中文测试内容\r\n"));
        assert_eq!(big_ok.invalid_sequences, 0);

        // Valid UTF-8 stays untouched even on CP936.
        let utf8_ok = decode_bytes_with_system_fallback(
            "UTF-8中文\n".as_bytes(),
            FallbackPreference::Unset,
            Some(encoding_rs::GBK),
        );
        assert_eq!(utf8_ok.text, "UTF-8中文\n");
        assert_eq!(utf8_ok.invalid_sequences, 0);

        // Explicit `Disabled` suppresses OS fallback AND suppresses lossy replacement counter.
        let disabled = decode_bytes_with_system_fallback(
            &gbk,
            FallbackPreference::Disabled,
            Some(encoding_rs::GBK),
        );
        assert!(disabled.text.contains('\u{FFFD}'));
        assert_eq!(disabled.invalid_sequences, 0);

        // When no fallback matches non-binary invalid UTF-8, replacements are counted accurately.
        let lossy = decode_bytes_with_system_fallback(&gbk, FallbackPreference::Unset, None);
        assert!(lossy.text.contains('\u{FFFD}'));
        assert!(lossy.invalid_sequences > 0);

        // Binary data with NUL bytes is never decoded as GBK and never triggers text warning.
        let mut bin = vec![0x89, b'P', b'N', b'G', 0x00];
        bin.extend_from_slice(&gbk);
        let bin_dec = decode_bytes_with_system_fallback(
            &bin,
            FallbackPreference::Explicit(encoding_rs::GBK),
            Some(encoding_rs::GBK),
        );
        assert_eq!(bin_dec.invalid_sequences, 0);
    }

    #[tokio::test]
    async fn gbk_fallback_works_across_builtins_child_stdout_and_preserves_raw_pipes() {
        let base = std::env::temp_dir().join(format!(
            "fastsh_issue37_gbk_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        let gbk_bytes = convert_bytes(
            "中文测试内容\n第二行GBK\n".as_bytes(),
            UTF_8,
            encoding_rs::GBK,
            false,
        )
        .unwrap();
        let gbk_file = base.join("gbk.txt");
        std::fs::write(&gbk_file, &gbk_bytes).unwrap();

        // 1. Inline FASTSH_FALLBACK_ENCODING=gbk works for cat, cat -n, head, slice, awk, sed, and child stdout.
        let child_cat = if cfg!(windows) {
            "FASTSH_FALLBACK_ENCODING=gbk cmd /c type gbk.txt"
        } else {
            "FASTSH_FALLBACK_ENCODING=gbk /bin/cat gbk.txt"
        };
        for cmd in [
            "FASTSH_FALLBACK_ENCODING=gbk cat gbk.txt",
            "FASTSH_FALLBACK_ENCODING=gbk cat -n gbk.txt",
            "FASTSH_FALLBACK_ENCODING=gbk head -n 1 gbk.txt",
            "FASTSH_FALLBACK_ENCODING=gbk slice gbk.txt:1-2",
            "FASTSH_FALLBACK_ENCODING=gbk awk '{print $0}' gbk.txt",
            "FASTSH_FALLBACK_ENCODING=gbk sed 's/测试/通过/' gbk.txt",
            child_cat,
        ] {
            let res = crate::shell::run_command_with_root(cmd, Some(&cwd_str), Some(5000), Some(&base))
                .await
                .unwrap();
            assert_eq!(res.exit_code, 0, "cmd={cmd} stderr={}", res.stderr);
            assert!(
                !res.stdout.contains('\u{FFFD}'),
                "cmd={cmd} lost characters: {}",
                res.stdout
            );
            assert!(
                res.stdout.contains("中文"),
                "cmd={cmd} missing decoded Chinese: {}",
                res.stdout
            );
            assert!(
                !res.stderr.contains("[encoding:"),
                "cmd={cmd} unexpected encoding warning: {}",
                res.stderr
            );
        }

        // 2. Redirects and pipes stay byte-transparent (zero double-decoding / corruption).
        let r_copy = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=gbk cat gbk.txt > copy.gbk",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_copy.exit_code, 0, "stderr: {}", r_copy.stderr);
        assert_eq!(std::fs::read(base.join("copy.gbk")).unwrap(), gbk_bytes);

        let r_pipe = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=gbk cat gbk.txt | iconv -f gbk -t utf-8",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_pipe.exit_code, 0, "stderr: {}", r_pipe.stderr);
        assert_eq!(r_pipe.stdout, "中文测试内容\n第二行GBK\n");

        // 3. Explicit FASTSH_FALLBACK_ENCODING=none suppresses warning cleanly; unset emits warning
        //    on non-CP936 hosts when invalid UTF-8 bytes are lossily replaced.
        let r_none = crate::shell::run_command_with_root(
            "FASTSH_FALLBACK_ENCODING=none cat gbk.txt",
            Some(&cwd_str),
            Some(5000),
            Some(&base),
        )
        .await
        .unwrap();
        assert_eq!(r_none.exit_code, 0);
        assert!(r_none.stdout.contains('\u{FFFD}'));
        assert!(!r_none.stderr.contains("[encoding:"));

        if system_console_encoding() != Some(encoding_rs::GBK)
            && system_console_encoding() != Some(encoding_rs::GB18030)
        {
            let r_warn = crate::shell::run_command_with_root(
                "cat gbk.txt",
                Some(&cwd_str),
                Some(5000),
                Some(&base),
            )
            .await
            .unwrap();
            assert_eq!(r_warn.exit_code, 0);
            if r_warn.stdout.contains('\u{FFFD}') {
                assert!(
                    r_warn.stderr.contains("[encoding:") && r_warn.stderr.contains("FASTSH_FALLBACK_ENCODING="),
                    "expected actionable encoding warning on stderr, got: {}",
                    r_warn.stderr
                );
            }
        }

        crate::workspace_cache::global().unwatch_root(&base);
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn utf16_bom_empty_and_non_nul_cjk_decode_cleanly() {
        // BOM-only UTF-16LE file (empty body).
        let (dec_empty, enc_empty) = decode_bytes_with_system_fallback_and_encoding(
            &[0xFF, 0xFE],
            FallbackPreference::Unset,
            None,
        );
        assert_eq!(dec_empty.text, "");
        assert_eq!(dec_empty.invalid_sequences, 0);
        assert_eq!(enc_empty, SourceEncoding::Utf16Le { bom: true });

        // BOM-only UTF-16BE file (empty body).
        let (dec_empty_be, enc_empty_be) = decode_bytes_with_system_fallback_and_encoding(
            &[0xFE, 0xFF],
            FallbackPreference::Unset,
            None,
        );
        assert_eq!(dec_empty_be.text, "");
        assert_eq!(enc_empty_be, SourceEncoding::Utf16Be { bom: true });

        // UTF-16LE "漢字" (U+6F22 U+5B57 -> 22 6F 57 5B): no NULs and a valid-ASCII body.
        let cjk_le = [0xFF, 0xFE, 0x22, 0x6F, 0x57, 0x5B];
        let (dec_cjk, enc_cjk) =
            decode_bytes_with_system_fallback_and_encoding(&cjk_le, FallbackPreference::Unset, None);
        assert_eq!(dec_cjk.text, "漢字");
        assert_eq!(dec_cjk.invalid_sequences, 0);
        assert_eq!(enc_cjk, SourceEncoding::Utf16Le { bom: true });

        // UTF-16BE "漢字" (6F 22 5B 57).
        let cjk_be = [0xFE, 0xFF, 0x6F, 0x22, 0x5B, 0x57];
        let (dec_cjk_be, enc_cjk_be) =
            decode_bytes_with_system_fallback_and_encoding(&cjk_be, FallbackPreference::Unset, None);
        assert_eq!(dec_cjk_be.text, "漢字");
        assert_eq!(enc_cjk_be, SourceEncoding::Utf16Be { bom: true });

        // The non-`_and_encoding` decoder takes the same BOM path.
        let plain = decode_bytes_with_system_fallback(&cjk_le, FallbackPreference::Unset, None);
        assert_eq!(plain.text, "漢字");
        assert_eq!(plain.invalid_sequences, 0);
        assert!(!plain.is_binary);

        // A BOM followed by a decoded U+0000 (binary payload) still does not decode as UTF-16.
        let bin = [0xFF, 0xFE, 0x00, 0x00, 0x41, 0x00];
        let (_, enc_bin) =
            decode_bytes_with_system_fallback_and_encoding(&bin, FallbackPreference::Unset, None);
        assert_eq!(enc_bin, SourceEncoding::Utf8);
    }
}
