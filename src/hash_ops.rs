//! Cryptographic hashing built-ins (`md5sum`, `sha1sum`, `sha256sum`, `sha384sum`,
//! `sha512sum`) and shared SHA-256 verification helper for `fastsh update`.
//! Windows hashes through CNG (`bcrypt.dll`); unix through the RustCrypto crates.

use std::fs::File;
use std::io::{self, Read};
use std::path::Path;
#[cfg(windows)]
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, Ordering};

use deno_task_shell::{ExecuteResult, ShellCommand, ShellCommandContext, ShellPipeReader};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
#[cfg(windows)]
use windows_sys::Win32::Security::Cryptography::{
    BCryptCloseAlgorithmProvider, BCryptCreateHash, BCryptDestroyHash, BCryptFinishHash,
    BCryptHashData, BCryptOpenAlgorithmProvider, BCRYPT_ALG_HANDLE, BCRYPT_HASH_HANDLE,
    BCRYPT_MD5_ALGORITHM, BCRYPT_SHA1_ALGORITHM, BCRYPT_SHA256_ALGORITHM, BCRYPT_SHA384_ALGORITHM,
    BCRYPT_SHA512_ALGORITHM,
};

use crate::args::{FlagSpec, ParseOptions, PosixArgParser};
use crate::shell::{arg_strings, ExecCtx, PathAccess};

const HASH_CHUNK_BYTES: usize = 64 * 1024;
#[cfg(windows)]
const MAX_DIGEST_BYTES: usize = 64;

pub(crate) const HASH_FLAGS: &[FlagSpec] = &[
    FlagSpec::flag("binary", Some('b'), Some("binary")),
    FlagSpec::flag("text", Some('t'), Some("text")),
    FlagSpec::flag("check", Some('c'), Some("check")),
    FlagSpec::flag("tag", None, Some("tag")),
    FlagSpec::flag("zero", Some('z'), Some("zero")),
    FlagSpec::flag("quiet", None, Some("quiet")),
    FlagSpec::flag("status", None, Some("status")),
    FlagSpec::flag("warn", Some('w'), Some("warn")),
    FlagSpec::flag("strict", None, Some("strict")),
    FlagSpec::flag("ignore_missing", None, Some("ignore-missing")),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HashAlgo {
    Md5,
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

impl HashAlgo {
    pub(crate) fn from_cmd_name(name: &str) -> Option<Self> {
        match name.to_ascii_lowercase().as_str() {
            "md5sum" => Some(Self::Md5),
            "sha1sum" => Some(Self::Sha1),
            "sha256sum" => Some(Self::Sha256),
            "sha384sum" => Some(Self::Sha384),
            "sha512sum" => Some(Self::Sha512),
            _ => None,
        }
    }

    pub(crate) fn cmd_name(self) -> &'static str {
        match self {
            Self::Md5 => "md5sum",
            Self::Sha1 => "sha1sum",
            Self::Sha256 => "sha256sum",
            Self::Sha384 => "sha384sum",
            Self::Sha512 => "sha512sum",
        }
    }

    pub(crate) fn bsd_tag(self) -> &'static str {
        match self {
            Self::Md5 => "MD5",
            Self::Sha1 => "SHA1",
            Self::Sha256 => "SHA256",
            Self::Sha384 => "SHA384",
            Self::Sha512 => "SHA512",
        }
    }

    pub(crate) fn digest_len(self) -> usize {
        match self {
            Self::Md5 => 16,
            Self::Sha1 => 20,
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    #[cfg(windows)]
    fn bcrypt_id(self) -> windows_sys::core::PCWSTR {
        match self {
            Self::Md5 => BCRYPT_MD5_ALGORITHM,
            Self::Sha1 => BCRYPT_SHA1_ALGORITHM,
            Self::Sha256 => BCRYPT_SHA256_ALGORITHM,
            Self::Sha384 => BCRYPT_SHA384_ALGORITHM,
            Self::Sha512 => BCRYPT_SHA512_ALGORITHM,
        }
    }
}

#[cfg(windows)]
struct AlgHandle(BCRYPT_ALG_HANDLE);

#[cfg(windows)]
impl AlgHandle {
    fn open(algo: HashAlgo) -> io::Result<Self> {
        let mut h: BCRYPT_ALG_HANDLE = null_mut();
        let status = unsafe { BCryptOpenAlgorithmProvider(&mut h, algo.bcrypt_id(), null(), 0) };
        if status < 0 || h.is_null() {
            return Err(io::Error::other(format!(
                "BCryptOpenAlgorithmProvider({}) failed (NTSTATUS 0x{:08x})",
                algo.bsd_tag(),
                status as u32
            )));
        }
        Ok(Self(h))
    }
}

#[cfg(windows)]
impl Drop for AlgHandle {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                BCryptCloseAlgorithmProvider(self.0, 0);
            }
        }
    }
}

#[cfg(windows)]
struct HashHandle(BCRYPT_HASH_HANDLE);

#[cfg(windows)]
impl HashHandle {
    fn create(alg: &AlgHandle) -> io::Result<Self> {
        let mut h: BCRYPT_HASH_HANDLE = null_mut();
        let status = unsafe { BCryptCreateHash(alg.0, &mut h, null_mut(), 0, null(), 0, 0) };
        if status < 0 || h.is_null() {
            return Err(io::Error::other(format!(
                "BCryptCreateHash failed (NTSTATUS 0x{:08x})",
                status as u32
            )));
        }
        Ok(Self(h))
    }

    fn update(&mut self, data: &[u8]) -> io::Result<()> {
        if data.is_empty() {
            return Ok(());
        }
        for chunk in data.chunks(u32::MAX as usize) {
            let status = unsafe { BCryptHashData(self.0, chunk.as_ptr(), chunk.len() as u32, 0) };
            if status < 0 {
                return Err(io::Error::other(format!(
                    "BCryptHashData failed (NTSTATUS 0x{:08x})",
                    status as u32
                )));
            }
        }
        Ok(())
    }

    fn finish(self, digest_len: usize) -> io::Result<String> {
        let mut out = [0u8; MAX_DIGEST_BYTES];
        let slice = &mut out[..digest_len];
        let status = unsafe { BCryptFinishHash(self.0, slice.as_mut_ptr(), digest_len as u32, 0) };
        if status < 0 {
            return Err(io::Error::other(format!(
                "BCryptFinishHash failed (NTSTATUS 0x{:08x})",
                status as u32
            )));
        }
        Ok(encode_hex_lower(slice))
    }
}

#[cfg(windows)]
impl Drop for HashHandle {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe {
                BCryptDestroyHash(self.0);
            }
        }
    }
}

#[cfg(unix)]
struct AlgHandle(HashAlgo);

#[cfg(unix)]
impl AlgHandle {
    fn open(algo: HashAlgo) -> io::Result<Self> {
        Ok(Self(algo))
    }
}

#[cfg(unix)]
enum HashHandle {
    Md5(md5::Md5),
    Sha1(sha1::Sha1),
    Sha256(sha2::Sha256),
    Sha384(sha2::Sha384),
    Sha512(sha2::Sha512),
}

#[cfg(unix)]
impl HashHandle {
    fn create(alg: &AlgHandle) -> io::Result<Self> {
        use sha2::Digest;
        Ok(match alg.0 {
            HashAlgo::Md5 => Self::Md5(md5::Md5::new()),
            HashAlgo::Sha1 => Self::Sha1(sha1::Sha1::new()),
            HashAlgo::Sha256 => Self::Sha256(sha2::Sha256::new()),
            HashAlgo::Sha384 => Self::Sha384(sha2::Sha384::new()),
            HashAlgo::Sha512 => Self::Sha512(sha2::Sha512::new()),
        })
    }

    fn update(&mut self, data: &[u8]) -> io::Result<()> {
        use sha2::Digest;
        match self {
            Self::Md5(h) => h.update(data),
            Self::Sha1(h) => h.update(data),
            Self::Sha256(h) => h.update(data),
            Self::Sha384(h) => h.update(data),
            Self::Sha512(h) => h.update(data),
        }
        Ok(())
    }

    fn finish(self, _digest_len: usize) -> io::Result<String> {
        use sha2::Digest;
        Ok(match self {
            Self::Md5(h) => encode_hex_lower(&h.finalize()),
            Self::Sha1(h) => encode_hex_lower(&h.finalize()),
            Self::Sha256(h) => encode_hex_lower(&h.finalize()),
            Self::Sha384(h) => encode_hex_lower(&h.finalize()),
            Self::Sha512(h) => encode_hex_lower(&h.finalize()),
        })
    }
}

fn encode_hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

enum StreamHashErr {
    Aborted,
    Io(io::Error),
}

fn hash_reader(
    alg: &AlgHandle,
    algo: HashAlgo,
    mut reader: impl Read,
    abort_flag: Option<&AtomicBool>,
) -> Result<String, StreamHashErr> {
    let mut handle = HashHandle::create(alg).map_err(StreamHashErr::Io)?;
    let mut buf = vec![0u8; HASH_CHUNK_BYTES];
    loop {
        if abort_flag.is_some_and(|f| f.load(Ordering::Relaxed)) {
            return Err(StreamHashErr::Aborted);
        }
        let n = reader.read(&mut buf).map_err(StreamHashErr::Io)?;
        if n == 0 {
            break;
        }
        handle.update(&buf[..n]).map_err(StreamHashErr::Io)?;
    }
    handle.finish(algo.digest_len()).map_err(StreamHashErr::Io)
}

fn hash_file_with_alg(
    alg: &AlgHandle,
    algo: HashAlgo,
    path: &Path,
    abort_flag: Option<&AtomicBool>,
) -> Result<String, StreamHashErr> {
    let meta = std::fs::metadata(path).map_err(StreamHashErr::Io)?;
    if meta.is_dir() {
        return Err(StreamHashErr::Io(io::Error::other("Is a directory")));
    }
    let file = File::open(path).map_err(StreamHashErr::Io)?;
    hash_reader(alg, algo, file, abort_flag)
}

/// Computes lowercase hex SHA-256 of a file using native Windows CNG (`bcrypt.dll`).
#[allow(dead_code)]
pub(crate) fn sha256_file(path: &Path) -> io::Result<String> {
    let alg = AlgHandle::open(HashAlgo::Sha256)?;
    match hash_file_with_alg(&alg, HashAlgo::Sha256, path, None) {
        Ok(hex) => Ok(hex),
        Err(StreamHashErr::Io(e)) => Err(e),
        Err(StreamHashErr::Aborted) => Err(io::Error::new(io::ErrorKind::Interrupted, "aborted")),
    }
}

/// Computes lowercase hex SHA-256 of an in-memory byte slice using native Windows CNG.
#[allow(dead_code)]
pub(crate) fn sha256_bytes(data: &[u8]) -> io::Result<String> {
    let alg = AlgHandle::open(HashAlgo::Sha256)?;
    let mut handle = HashHandle::create(&alg)?;
    handle.update(data)?;
    handle.finish(HashAlgo::Sha256.digest_len())
}

struct PipeReader(ShellPipeReader);

impl Read for PipeReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.read(buf)
    }
}

fn format_digest_line(
    algo: HashAlgo,
    digest: &str,
    display_name: &str,
    binary: bool,
    tag: bool,
    zero: bool,
) -> String {
    let term = if zero { '\0' } else { '\n' };
    if tag {
        return format!("{} ({}) = {}{}", algo.bsd_tag(), display_name, digest, term);
    }
    let mode_char = if binary { '*' } else { ' ' };
    if !zero && (display_name.contains('\n') || display_name.contains('\r')) {
        let escaped = display_name
            .replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('\r', "\\r");
        return format!("\\{digest} {mode_char}{escaped}{term}");
    }
    format!("{digest} {mode_char}{display_name}{term}")
}

fn unescape_gnu_filename(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn is_hex_digest(s: &str, expected_hex_len: usize) -> bool {
    s.len() == expected_hex_len && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Parses one GNU or BSD checksum line into `(expected_hex, target_path)`.
fn parse_checksum_line(line: &str, algo: HashAlgo) -> Option<(&str, String)> {
    let expected_hex_len = algo.digest_len() * 2;
    let trimmed = line.strip_suffix('\r').unwrap_or(line);
    if trimmed.is_empty() {
        return None;
    }

    // BSD tag format: `SHA256 (path/to/file) = <hex>` (or `\<ALGO> (...) = <hex>`)
    let (bsd_escaped, bsd_rest) = match trimmed.strip_prefix('\\') {
        Some(r) => (true, r),
        None => (false, trimmed),
    };
    let tag_prefix = format!("{} (", algo.bsd_tag());
    if let Some(after_tag) = bsd_rest.strip_prefix(&tag_prefix) {
        if let Some((path_part, hex_part)) = after_tag.rsplit_once(") = ") {
            let hex = hex_part.trim();
            if is_hex_digest(hex, expected_hex_len) && !path_part.is_empty() {
                let path = if bsd_escaped {
                    unescape_gnu_filename(path_part)
                } else {
                    path_part.to_string()
                };
                return Some((hex, path));
            }
        }
    }

    // GNU format: `[\]<hex> [ *]<filename>`
    let (gnu_escaped, rest) = match trimmed.strip_prefix('\\') {
        Some(r) => (true, r),
        None => (false, trimmed),
    };
    // Shortest valid form is `<hex>\t<1-byte name>`.
    if rest.len() < expected_hex_len + 2 {
        return None;
    }
    let bytes = rest.as_bytes();
    // Validate raw ASCII hex bytes BEFORE slicing `rest`, so a multi-byte UTF-8
    // char straddling `expected_hex_len` can never hit a char-boundary panic.
    if !bytes[..expected_hex_len].iter().all(u8::is_ascii_hexdigit) {
        return None;
    }
    let hex_part = &rest[..expected_hex_len];
    // Standard GNU has two spaces or space + '*', and tolerate a single tab separator
    // followed by a non-empty filename.
    let file_part = if bytes.len() > expected_hex_len + 2
        && bytes[expected_hex_len] == b' '
        && matches!(bytes[expected_hex_len + 1], b' ' | b'*')
    {
        &rest[expected_hex_len + 2..]
    } else if bytes[expected_hex_len] == b'\t' {
        &rest[expected_hex_len + 1..]
    } else {
        return None;
    };
    if file_part.is_empty() {
        return None;
    }
    let path = if gnu_escaped {
        unescape_gnu_filename(file_part)
    } else {
        file_part.to_string()
    };
    Some((hex_part, path))
}

#[allow(clippy::too_many_arguments)]
fn run_check_mode(
    algo: HashAlgo,
    alg: &AlgHandle,
    files: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    mut stdin: Option<ShellPipeReader>,
    quiet: bool,
    status_only: bool,
    warn: bool,
    strict: bool,
    ignore_missing: bool,
) -> (i32, String, String) {
    let cmd = algo.cmd_name();
    let inputs: Vec<String> = if files.is_empty() {
        vec!["-".to_string()]
    } else {
        files.to_vec()
    };

    let mut out = String::new();
    let mut err = String::new();
    let mut overall_fail = false;

    for list_src in &inputs {
        let mut raw_list = Vec::new();
        let read_res: Result<(), String> = if list_src == "-" {
            if let Some(st) = stdin.take() {
                PipeReader(st)
                    .read_to_end(&mut raw_list)
                    .map(|_| ())
                    .map_err(|e| format!("{cmd}: -: {e}"))
            } else {
                Ok(())
            }
        } else {
            match ctx.resolve_path(cwd, list_src, PathAccess::Read) {
                Ok(resolved) => std::fs::read(&resolved)
                    .map(|b| raw_list = b)
                    .map_err(|e| format!("{cmd}: {list_src}: {e}")),
                Err(msg) => Err(msg),
            }
        };
        if let Err(msg) = read_res {
            if !status_only {
                err.push_str(&msg);
                err.push('\n');
            }
            overall_fail = true;
            continue;
        }

        let text = String::from_utf8_lossy(&raw_list);
        let mut valid_lines = 0usize;
        let mut matched_lines = 0usize;
        let mut bad_lines = 0usize;
        let mut failed_reads = 0usize;
        let mut failed_checksums = 0usize;

        for (idx, line) in text.lines().enumerate() {
            if ctx.stats.abort_flag.load(Ordering::Relaxed) {
                return (124, out, err);
            }
            let stripped = line.strip_suffix('\r').unwrap_or(line);
            if stripped.trim().is_empty() || stripped.starts_with('#') {
                continue;
            }
            let Some((expected_hex, target_raw)) = parse_checksum_line(stripped, algo) else {
                bad_lines += 1;
                if warn && !status_only {
                    err.push_str(&format!(
                        "{cmd}: {list_src}: {}: improperly formatted {} checksum line\n",
                        idx + 1,
                        algo.bsd_tag()
                    ));
                }
                continue;
            };
            valid_lines += 1;

            let resolved = match ctx.resolve_path(cwd, &target_raw, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    failed_reads += 1;
                    if !status_only {
                        err.push_str(&msg);
                        err.push('\n');
                        out.push_str(&format!("{target_raw}: FAILED open or read\n"));
                    }
                    continue;
                }
            };

            match hash_file_with_alg(alg, algo, &resolved, Some(&ctx.stats.abort_flag)) {
                Ok(actual_hex) => {
                    if actual_hex.eq_ignore_ascii_case(expected_hex) {
                        matched_lines += 1;
                        if !quiet && !status_only {
                            out.push_str(&format!("{target_raw}: OK\n"));
                        }
                    } else {
                        failed_checksums += 1;
                        if !status_only {
                            out.push_str(&format!("{target_raw}: FAILED\n"));
                        }
                    }
                }
                Err(StreamHashErr::Aborted) => return (124, out, err),
                Err(StreamHashErr::Io(e))
                    if ignore_missing && e.kind() == io::ErrorKind::NotFound => {}
                Err(StreamHashErr::Io(e)) => {
                    failed_reads += 1;
                    if !status_only {
                        err.push_str(&format!("{cmd}: {target_raw}: {e}\n"));
                        out.push_str(&format!("{target_raw}: FAILED open or read\n"));
                    }
                }
            }
        }

        if valid_lines == 0 {
            overall_fail = true;
            if !status_only {
                err.push_str(&format!(
                    "{cmd}: {list_src}: no properly formatted {} checksum lines found\n",
                    algo.bsd_tag()
                ));
            }
            continue;
        }
        if ignore_missing && matched_lines == 0 && failed_checksums == 0 && failed_reads == 0 {
            overall_fail = true;
            if !status_only {
                err.push_str(&format!("{cmd}: {list_src}: no file was verified\n"));
            }
        }
        if bad_lines > 0 {
            if strict {
                overall_fail = true;
            }
            if !status_only {
                err.push_str(&format!(
                    "{cmd}: WARNING: {bad_lines} line(s) improperly formatted\n"
                ));
            }
        }
        if failed_reads > 0 {
            overall_fail = true;
            if !status_only {
                err.push_str(&format!(
                    "{cmd}: WARNING: {failed_reads} listed file(s) could not be read\n"
                ));
            }
        }
        if failed_checksums > 0 {
            overall_fail = true;
            if !status_only {
                err.push_str(&format!(
                    "{cmd}: WARNING: {failed_checksums} computed checksum(s) did NOT match\n"
                ));
            }
        }
    }

    (if overall_fail { 1 } else { 0 }, out, err)
}

pub(crate) fn run_hash_sync(
    algo: HashAlgo,
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    mut stdin: Option<ShellPipeReader>,
) -> (i32, String, String) {
    let cmd = algo.cmd_name();
    let parsed = match PosixArgParser::parse(cmd, HASH_FLAGS, args, ParseOptions::default()) {
        Ok(p) => p,
        Err(msg) => return (1, String::new(), format!("{msg}\n")),
    };

    let binary = parsed.has("binary");
    let _text = parsed.has("text");
    let check = parsed.has("check");
    let tag = parsed.has("tag");
    let zero = parsed.has("zero");
    let quiet = parsed.has("quiet");
    let status_only = parsed.has("status");
    let warn = parsed.has("warn");
    let strict = parsed.has("strict");
    let ignore_missing = parsed.has("ignore_missing");
    let files = parsed.into_positionals();

    if check && tag {
        return (
            1,
            String::new(),
            format!("{cmd}: the --tag option is meaningless when verifying checksums\n"),
        );
    }
    if !check && (quiet || status_only || warn || strict || ignore_missing) {
        return (
            1,
            String::new(),
            format!(
                "{cmd}: --quiet/--status/--warn/--strict/--ignore-missing are only meaningful with -c/--check\n"
            ),
        );
    }

    let alg = match AlgHandle::open(algo) {
        Ok(a) => a,
        Err(e) => return (1, String::new(), format!("{cmd}: {e}\n")),
    };

    if check {
        return run_check_mode(
            algo,
            &alg,
            &files,
            cwd,
            ctx,
            stdin,
            quiet,
            status_only,
            warn,
            strict,
            ignore_missing,
        );
    }

    let targets: Vec<String> = if files.is_empty() {
        vec!["-".to_string()]
    } else {
        files
    };

    let mut out = String::new();
    let mut err = String::new();
    let mut code = 0;

    for raw in &targets {
        if ctx.stats.abort_flag.load(Ordering::Relaxed) {
            return (124, out, err);
        }
        let digest_res = if raw == "-" {
            if let Some(st) = stdin.take() {
                hash_reader(&alg, algo, PipeReader(st), Some(&ctx.stats.abort_flag))
            } else {
                hash_reader(&alg, algo, io::empty(), Some(&ctx.stats.abort_flag))
            }
        } else {
            let resolved = match ctx.resolve_path(cwd, raw, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    err.push_str(&msg);
                    err.push('\n');
                    code = 1;
                    continue;
                }
            };
            hash_file_with_alg(&alg, algo, &resolved, Some(&ctx.stats.abort_flag))
        };

        match digest_res {
            Ok(hex) => {
                out.push_str(&format_digest_line(algo, &hex, raw, binary, tag, zero));
            }
            Err(StreamHashErr::Aborted) => return (124, out, err),
            Err(StreamHashErr::Io(e)) => {
                err.push_str(&format!("{cmd}: {raw}: {e}\n"));
                code = 1;
            }
        }
    }

    (code, out, err)
}

pub(crate) struct HashCommand {
    pub algo: HashAlgo,
    pub ctx: ExecCtx,
}

impl ShellCommand for HashCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let algo = self.algo;
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = Some(context.stdin);
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                let (code, o, e) = run_hash_sync(algo, &args, &cwd, &ctx, stdin);
                if !o.is_empty() {
                    let _ = stdout.write_all(o.as_bytes());
                }
                if !e.is_empty() {
                    let _ = stderr.write_all(e.as_bytes());
                }
                code
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shell::{run_command, run_command_with_root};

    #[test]
    fn cng_known_rfc_and_fips_test_vectors() {
        let alg_md5 = AlgHandle::open(HashAlgo::Md5).unwrap();
        let alg_sha1 = AlgHandle::open(HashAlgo::Sha1).unwrap();
        let alg_sha256 = AlgHandle::open(HashAlgo::Sha256).unwrap();
        let alg_sha384 = AlgHandle::open(HashAlgo::Sha384).unwrap();
        let alg_sha512 = AlgHandle::open(HashAlgo::Sha512).unwrap();

        let h = |alg: &AlgHandle, a: HashAlgo, s: &[u8]| -> String {
            let mut hh = HashHandle::create(alg).unwrap();
            hh.update(s).unwrap();
            hh.finish(a.digest_len()).unwrap()
        };

        // Empty input vectors
        assert_eq!(h(&alg_md5, HashAlgo::Md5, b""), "d41d8cd98f00b204e9800998ecf8427e");
        assert_eq!(h(&alg_sha1, HashAlgo::Sha1, b""), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
        assert_eq!(
            h(&alg_sha256, HashAlgo::Sha256, b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            h(&alg_sha384, HashAlgo::Sha384, b""),
            "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"
        );
        assert_eq!(
            h(&alg_sha512, HashAlgo::Sha512, b""),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );

        // "abc" FIPS vectors + binary CRLF raw-byte preservation
        assert_eq!(h(&alg_md5, HashAlgo::Md5, b"abc"), "900150983cd24fb0d6963f7d28e17f72");
        assert_eq!(h(&alg_sha1, HashAlgo::Sha1, b"abc"), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(
            sha256_bytes(b"abc").unwrap(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // Binary bytes with NUL + CRLF must NOT be mangled.
        assert_ne!(
            sha256_bytes(b"a\r\nb\x00").unwrap(),
            sha256_bytes(b"a\nb\x00").unwrap()
        );
    }

    #[tokio::test]
    async fn hash_builtins_stdin_files_check_and_root_fence() {
        let dir = std::env::temp_dir().join(format!("fastsh_hash_ops_{}", std::process::id()));
        let outside = std::env::temp_dir().join(format!("fastsh_hash_outside_{}.txt", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("hello.bin"), b"abc\r\n\x00").unwrap();
        std::fs::write(&outside, b"secret\n").unwrap();

        let cwd_s = dir.to_string_lossy().to_string();

        // Stdin pipeline (zero external spawns)
        let r_stdin = run_command("printf 'abc' | sha256sum", Some(&cwd_s), Some(5_000))
            .await
            .unwrap();
        assert_eq!(r_stdin.exit_code, 0, "stderr={}", r_stdin.stderr);
        assert!(r_stdin.used_builtin && !r_stdin.used_external);
        assert_eq!(
            r_stdin.stdout,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  -\n"
        );

        // File hashing + round-trip `-c` verification (GNU + BSD --tag)
        let expected_bin = sha256_bytes(b"abc\r\n\x00").unwrap();
        let r_file = run_command_with_root("sha256sum hello.bin", Some(&cwd_s), Some(5_000), Some(&dir))
            .await
            .unwrap();
        assert_eq!(r_file.exit_code, 0);
        assert_eq!(r_file.stdout, format!("{expected_bin}  hello.bin\n"));

        std::fs::write(dir.join("SUMS.txt"), &r_file.stdout).unwrap();
        let r_chk = run_command_with_root("sha256sum -c SUMS.txt", Some(&cwd_s), Some(5_000), Some(&dir))
            .await
            .unwrap();
        assert_eq!(r_chk.exit_code, 0, "stderr={}", r_chk.stderr);
        assert_eq!(r_chk.stdout, "hello.bin: OK\n");

        // BSD --tag format round-trip
        let r_tag = run_command_with_root(
            "sha256sum --tag hello.bin | sha256sum -c -",
            Some(&cwd_s),
            Some(5_000),
            Some(&dir),
        )
        .await
        .unwrap();
        assert_eq!(r_tag.exit_code, 0, "stderr={}", r_tag.stderr);
        assert_eq!(r_tag.stdout, "hello.bin: OK\n");

        // Root fence enforcement inside `-c` checksum file!
        let outside_s = outside.to_string_lossy().replace('\\', "/");
        std::fs::write(
            dir.join("ESCAPE.txt"),
            format!("{expected_bin}  {outside_s}\n"),
        )
        .unwrap();
        let r_esc = run_command_with_root("sha256sum -c ESCAPE.txt", Some(&cwd_s), Some(5_000), Some(&dir))
            .await
            .unwrap();
        assert_ne!(r_esc.exit_code, 0);
        assert!(
            r_esc.stderr.contains("[blocked by --root"),
            "expected root fence block in -c, got stderr={}",
            r_esc.stderr
        );

        // Tampered checksum fails with exit 1
        std::fs::write(
            dir.join("BAD.txt"),
            "0000000000000000000000000000000000000000000000000000000000000000  hello.bin\n",
        )
        .unwrap();
        let r_bad = run_command_with_root("sha256sum -c BAD.txt", Some(&cwd_s), Some(5_000), Some(&dir))
            .await
            .unwrap();
        assert_eq!(r_bad.exit_code, 1);
        assert!(r_bad.stdout.contains("hello.bin: FAILED"));

        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_file(&outside);
    }

    #[test]
    fn parse_checksum_line_utf8_boundary_and_short_tab_filename() {
        // Multi-byte UTF-8 char straddling the hex boundary must not panic.
        let mut bad = "a".repeat(31);
        bad.push_str("\u{e9}  file.txt");
        assert!(parse_checksum_line(&bad, HashAlgo::Md5).is_none());
        let mut bad2 = "a".repeat(32);
        bad2.push_str("\u{e9}file.txt");
        assert!(parse_checksum_line(&bad2, HashAlgo::Md5).is_none());

        // 1-byte filename with tab separator is accepted.
        let hex = "d41d8cd98f00b204e9800998ecf8427e";
        let tab_line = format!("{hex}\ta");
        let parsed = parse_checksum_line(&tab_line, HashAlgo::Md5)
            .expect("tab + 1-byte filename");
        assert_eq!(parsed.0, hex);
        assert_eq!(parsed.1, "a");

        // 1-byte filename with GNU two-space / binary separators.
        assert_eq!(parse_checksum_line(&format!("{hex}  a"), HashAlgo::Md5).unwrap().1, "a");
        assert_eq!(parse_checksum_line(&format!("{hex} *a"), HashAlgo::Md5).unwrap().1, "a");

        // Empty filenames are rejected.
        assert!(parse_checksum_line(&format!("{hex}  "), HashAlgo::Md5).is_none());
        assert!(parse_checksum_line(&format!("{hex}\t"), HashAlgo::Md5).is_none());
    }
}
