use std::borrow::Cow;
use std::collections::hash_map::{DefaultHasher, RandomState};
use std::collections::{HashMap, HashSet};
use std::ffi::{c_void, OsStr, OsString};
use std::hash::{BuildHasher, Hash, Hasher};
use std::io::Read;
use std::os::windows::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use windows_sys::Win32::Foundation::{
    CloseHandle, GetLastError, SetHandleInformation, ERROR_INVALID_PARAMETER, GENERIC_WRITE,
    HANDLE, HANDLE_FLAG_INHERIT, INVALID_HANDLE_VALUE, STILL_ACTIVE,
};
use windows_sys::Win32::Security::SECURITY_ATTRIBUTES;
use windows_sys::Win32::Storage::FileSystem::{
    CreateFileW, GetVolumeInformationW, GetVolumePathNameW, ReadFile, WriteFile,
    FILE_ATTRIBUTE_NORMAL, FILE_FLAG_FIRST_PIPE_INSTANCE, FILE_FLAG_OVERLAPPED, OPEN_EXISTING,
    PIPE_ACCESS_INBOUND,
};
use windows_sys::Win32::System::IO::{
    CancelIoEx, CreateIoCompletionPort, GetOverlappedResult, GetQueuedCompletionStatus,
    PostQueuedCompletionStatus, OVERLAPPED,
};
use windows_sys::Win32::System::JobObjects::{
    AssignProcessToJobObject, CreateJobObjectW, JobObjectAssociateCompletionPortInformation,
    JobObjectExtendedLimitInformation, SetInformationJobObject, TerminateJobObject,
    JOBOBJECT_ASSOCIATE_COMPLETION_PORT, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
    JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
};
use windows_sys::Win32::System::Pipes::{
    ConnectNamedPipe, CreateNamedPipeW, CreatePipe, PIPE_READMODE_BYTE, PIPE_REJECT_REMOTE_CLIENTS,
    PIPE_TYPE_BYTE, PIPE_WAIT,
};
use windows_sys::Win32::System::Threading::{
    CreateEventW, CreateProcessW, DeleteProcThreadAttributeList, GetExitCodeProcess,
    InitializeProcThreadAttributeList, OpenProcess, QueryFullProcessImageNameW,
    RegisterWaitForSingleObject, ResumeThread, SetEvent, TerminateProcess, UnregisterWaitEx,
    UpdateProcThreadAttribute, WaitForSingleObject, CREATE_NO_WINDOW, CREATE_SUSPENDED,
    CREATE_UNICODE_ENVIRONMENT, EXTENDED_STARTUPINFO_PRESENT, INFINITE,
    LPPROC_THREAD_ATTRIBUTE_LIST, PROCESS_INFORMATION, PROCESS_QUERY_LIMITED_INFORMATION,
    PROC_THREAD_ATTRIBUTE_HANDLE_LIST, STARTF_USESTDHANDLES, STARTUPINFOEXW, STARTUPINFOW,
    WT_EXECUTEONLYONCE,
};

pub(crate) use crate::runner_common::*;

const WAIT_TIMEOUT_WIN32: u32 = 0x0000_0102;
const JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO: u32 = 4;
const JOB_OBJECT_MSG_NEW_PROCESS: u32 = 6;
const JOB_OBJECT_MSG_EXIT_PROCESS: u32 = 7;
const JOB_OBJECT_MSG_ABNORMAL_EXIT_PROCESS: u32 = 8;

const IOCP_KEY_JOB: usize = 1;
const IOCP_KEY_STDOUT: usize = 2;
const IOCP_KEY_STDERR: usize = 3;
const IOCP_KEY_ABORT: usize = 4;

const MAX_WIN32_CMDLINE_UTF16: usize = 32_767;
const MAX_CMD_EXE_CHARS: usize = 8_191;

static PIPE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Safe RAII wrapper around a Win32 `HANDLE`.
pub struct OwnedHandle(pub HANDLE);

/// The kill-on-close Job Object that owns a child's process tree.
pub type JobHandle = OwnedHandle;

unsafe impl Send for OwnedHandle {}
unsafe impl Sync for OwnedHandle {}

impl OwnedHandle {
    pub fn is_valid(&self) -> bool {
        !self.0.is_null() && self.0 != INVALID_HANDLE_VALUE
    }

    pub fn raw(&self) -> HANDLE {
        self.0
    }
}

impl Drop for OwnedHandle {
    fn drop(&mut self) {
        if self.is_valid() {
            unsafe {
                CloseHandle(self.0);
            }
            self.0 = null_mut();
        }
    }
}

/// Creates an unnamed manual-reset Win32 event object (initially nonsignaled).
pub fn create_manual_reset_event() -> Result<OwnedHandle, String> {
    let h = unsafe { CreateEventW(null(), 1, 0, null()) };
    if h.is_null() {
        return Err(format!("CreateEventW failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok(OwnedHandle(h))
}

/// Signals a Win32 event handle.
pub fn signal_event(handle: &OwnedHandle) {
    if handle.is_valid() {
        unsafe {
            SetEvent(handle.raw());
        }
    }
}

struct AttrListBuf {
    buf: Vec<usize>,
    _handles: Box<[HANDLE]>,
    initialized: bool,
}

impl AttrListBuf {
    fn new_with_handle_list(handles: &[HANDLE]) -> Result<Self, String> {
        let mut size: usize = 0;
        unsafe {
            InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut size);
        }
        if size == 0 {
            return Err("InitializeProcThreadAttributeList returned size 0".to_string());
        }
        let words = size.div_ceil(std::mem::size_of::<usize>());
        let mut buf = vec![0usize; words];
        let ptr = buf.as_mut_ptr() as LPPROC_THREAD_ATTRIBUTE_LIST;
        let ok = unsafe { InitializeProcThreadAttributeList(ptr, 1, 0, &mut size) };
        if ok == 0 {
            return Err(format!(
                "InitializeProcThreadAttributeList failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        let owned_handles: Box<[HANDLE]> = handles.to_vec().into_boxed_slice();
        let handles_ptr = owned_handles.as_ptr() as *const c_void;
        let handles_bytes = std::mem::size_of_val(owned_handles.as_ref());
        let mut list = Self {
            buf,
            _handles: owned_handles,
            initialized: true,
        };
        let ok = unsafe {
            UpdateProcThreadAttribute(
                list.as_mut_ptr(),
                0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST as usize,
                handles_ptr,
                handles_bytes,
                null_mut(),
                null(),
            )
        };
        if ok == 0 {
            return Err(format!(
                "UpdateProcThreadAttribute failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        Ok(list)
    }

    fn as_mut_ptr(&mut self) -> LPPROC_THREAD_ATTRIBUTE_LIST {
        self.buf.as_mut_ptr() as LPPROC_THREAD_ATTRIBUTE_LIST
    }
}

impl Drop for AttrListBuf {
    fn drop(&mut self) {
        if self.initialized {
            unsafe {
                DeleteProcThreadAttributeList(self.as_mut_ptr());
            }
            self.initialized = false;
        }
    }
}

/// Live isolated process + Job Object + pipe handles (compat wrapper).
#[allow(dead_code)]
pub struct SpawnedProcess {
    pub job: OwnedHandle,
    pub process: OwnedHandle,
    pub pid: u32,
    pub stdin_write: Option<OwnedHandle>,
    pub stdout_read: Option<OwnedHandle>,
    pub stderr_read: Option<OwnedHandle>,
}

#[derive(Clone)]
struct CachedPathEntry {
    resolved: PathBuf,
    /// Directories checked (in search order up to and including the directory containing `resolved`)
    /// paired with their observed modification timestamp (ns) to detect shadowing/staleness.
    /// For global (`store_cwd == ""`) entries, caller `cwd` is excluded so local shadowing is
    /// checked against the active caller's `cwd` instead of freezing caller1's `cwd`.
    prefix_dirs: Vec<(PathBuf, Option<u128>)>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct PathCacheKey {
    path_hash: u64,
    pathext_key: String,
    cwd_key: String,
    cmd_key: String,
}

trait PathCacheLookup {
    fn key_parts(&self) -> (u64, &str, &str, &str);
}

impl PathCacheLookup for PathCacheKey {
    fn key_parts(&self) -> (u64, &str, &str, &str) {
        (
            self.path_hash,
            &self.pathext_key,
            &self.cwd_key,
            &self.cmd_key,
        )
    }
}

impl<'a> std::borrow::Borrow<dyn PathCacheLookup + 'a> for PathCacheKey {
    fn borrow(&self) -> &(dyn PathCacheLookup + 'a) {
        self
    }
}

impl PartialEq for dyn PathCacheLookup + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.key_parts() == other.key_parts()
    }
}

impl Eq for dyn PathCacheLookup + '_ {}

impl Hash for dyn PathCacheLookup + '_ {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key_parts().hash(state);
    }
}

struct BorrowedPathKey<'a>(u64, &'a str, &'a str, &'a str);

impl PathCacheLookup for BorrowedPathKey<'_> {
    fn key_parts(&self) -> (u64, &str, &str, &str) {
        (self.0, self.1, self.2, self.3)
    }
}

type PathCacheMap = HashMap<PathCacheKey, CachedPathEntry>;

static PATH_CACHE: OnceLock<parking_lot::RwLock<PathCacheMap>> = OnceLock::new();
fn hash_os_str(s: &OsStr) -> u64 {
    let mut h = DefaultHasher::new();
    s.hash(&mut h);
    h.finish()
}

fn is_win32_runnable_ext(ext_with_dot_lower: &str) -> bool {
    matches!(ext_with_dot_lower, ".com" | ".exe" | ".bat" | ".cmd")
}

fn pathext_candidates(env: &HashMap<OsString, OsString>) -> Vec<String> {
    let raw_opt = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATHEXT"))
        .map(|(_, v)| v.to_string_lossy().into_owned());
    let Some(raw) = raw_opt else {
        return vec![".com".into(), ".exe".into(), ".bat".into(), ".cmd".into()];
    };
    if raw.trim().is_empty() {
        return vec![".com".into(), ".exe".into(), ".bat".into(), ".cmd".into()];
    }
    let mut exts = Vec::new();
    for part in raw.split(';') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let dot = if trimmed.starts_with('.') {
            trimmed.to_ascii_lowercase()
        } else {
            format!(".{}", trimmed.to_ascii_lowercase())
        };
        if is_win32_runnable_ext(&dot) && !exts.contains(&dot) {
            exts.push(dot);
        }
    }
    exts
}

fn dir_mtime_ns(dir: &Path) -> Option<u128> {
    std::fs::metadata(dir)
        .ok()
        .and_then(|m| m.modified().ok())
        .and_then(|st| st.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
}

fn resolve_candidate_in_dir(candidate: &Path, exts: &[String]) -> Option<PathBuf> {
    let ext_lower = candidate
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| format!(".{}", e.to_ascii_lowercase()));

    match ext_lower.as_deref() {
        Some(ext) if is_win32_runnable_ext(ext) => {
            if candidate.is_file() {
                return Some(candidate.to_path_buf());
            }
            for pathext in exts {
                let with_ext = PathBuf::from(format!("{}{}", candidate.display(), pathext));
                if with_ext.is_file() {
                    return Some(with_ext);
                }
            }
            None
        }
        _ => {
            // Extensionless or dotted non-runnable stem (e.g. `foo.bar` -> `foo.bar.cmd`):
            // check runnable PATHEXT targets before extensionless fallback.
            for pathext in exts {
                let with_ext = PathBuf::from(format!("{}{}", candidate.display(), pathext));
                if with_ext.is_file() {
                    return Some(with_ext);
                }
            }
            if ext_lower.is_none() && candidate.is_file() {
                return Some(candidate.to_path_buf());
            }
            None
        }
    }
}

const PS_APPROVED_VERBS: &[&str] = &[
    "get", "set", "new", "remove", "copy", "move", "rename", "test", "resolve", "join", "split",
    "select", "where", "foreach", "measure", "sort", "group", "compare", "format", "out", "write",
    "read", "clear", "add", "invoke", "start", "stop", "restart", "convertto", "convertfrom",
    "export", "import", "expand", "compress", "enable", "disable",
];

const PS_COMMON_NOUNS: &[&str] = &[
    "childitem", "content", "item", "itemproperty", "location", "process", "service",
    "ciminstance", "wmiobject", "filehash", "command", "help", "date", "member", "object",
    "string", "table", "list", "file", "null", "host", "output", "path", "webrequest",
    "restmethod", "expression", "json", "csv",
];

fn looks_like_powershell_cmdlet(raw: &str) -> bool {
    let Some((verb, noun)) = raw.split_once('-') else {
        return false;
    };
    if noun.is_empty() || !noun.bytes().all(|b| b.is_ascii_alphabetic()) {
        return false;
    }
    if !PS_APPROVED_VERBS.iter().any(|v| verb.eq_ignore_ascii_case(v)) {
        return false;
    }
    // Match PascalCase `<Verb>-<UpperNoun>` (e.g. `Expand-Archive`, `Test-NetConnection`) OR
    // common lowercase cmdlets (`get-childitem`) without false positives on Unix tools (`test-runner`).
    (verb.as_bytes()[0].is_ascii_uppercase() && noun.as_bytes()[0].is_ascii_uppercase())
        || PS_COMMON_NOUNS.iter().any(|n| noun.eq_ignore_ascii_case(n))
}

fn format_command_not_found(raw: &str) -> String {
    if looks_like_powershell_cmdlet(raw) {
        format!(
            "{raw}: command not found (PowerShell cmdlet — fastsh executes POSIX commands like ls, fd, rg, cat, jq; use POSIX built-ins or fall back to pwsh)"
        )
    } else {
        format!("{raw}: command not found")
    }
}

/// Resolves an external executable name (respecting `PATH`, `PATHEXT`, and `cwd`) with caching.
pub fn resolve_executable(
    cmd_name: &OsStr,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<PathBuf, String> {
    let raw = cmd_name.to_string_lossy();
    if raw.is_empty() || raw.contains('\0') {
        return Err(format!("{}: command not found", raw));
    }
    let has_sep = raw.contains('/') || raw.contains('\\') || raw.contains(':');
    let exts = pathext_candidates(env);
    if has_sep {
        let p = PathBuf::from(raw.replace('/', "\\"));
        let candidate = if p.is_absolute() { p } else { cwd.join(p) };
        if let Some(hit) = resolve_candidate_in_dir(&candidate, &exts) {
            return Ok(hit);
        }
        return Err(format!("{}: command not found", raw));
    }

    let path_var = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATH"))
        .map(|(_, v)| v.as_os_str());
    let path_hash = path_var.map(hash_os_str).unwrap_or(0);
    let pathext_key = exts.join(";");
    let path_has_relative = path_var
        .map(|pv| {
            std::env::split_paths(pv)
                .any(|seg| !seg.as_os_str().is_empty() && seg.is_relative())
        })
        .unwrap_or(false);
    let cwd_key = cwd.to_string_lossy().to_ascii_lowercase();
    let cmd_key = raw.to_ascii_lowercase();
    let cache = PATH_CACHE.get_or_init(|| parking_lot::RwLock::new(HashMap::new()));

    // Phase 1: short read-lock RAM lookup (zero disk syscalls while locked).
    let candidate_hit: Option<(bool, CachedPathEntry)> = {
        let guard = cache.read();
        let cwd_lookup = BorrowedPathKey(path_hash, &pathext_key, &cwd_key, &cmd_key);
        if let Some(entry) = guard.get(&cwd_lookup as &dyn PathCacheLookup) {
            Some((true, entry.clone()))
        } else if !path_has_relative {
            let global_lookup = BorrowedPathKey(path_hash, &pathext_key, "", &cmd_key);
            guard
                .get(&global_lookup as &dyn PathCacheLookup)
                .map(|entry| (false, entry.clone()))
        } else {
            None
        }
    };

    // Phase 2: lock-free disk stat validation.
    if let Some((is_cwd_specific, entry)) = candidate_hit {
        // For global PATH entries, always check whether the current `cwd` shadows PATH locally.
        if !is_cwd_specific {
            if let Some(local_hit) = resolve_candidate_in_dir(&cwd.join(cmd_name), &exts) {
                return Ok(local_hit);
            }
        }
        let dirs_fresh = entry
            .prefix_dirs
            .iter()
            .all(|(dir, old_mt)| dir_mtime_ns(dir) == *old_mt);
        if dirs_fresh && entry.resolved.is_file() {
            return Ok(entry.resolved);
        }
        let mut guard = cache.write();
        let stale_key = PathCacheKey {
            path_hash,
            pathext_key: pathext_key.clone(),
            cwd_key: if is_cwd_specific {
                cwd_key.clone()
            } else {
                String::new()
            },
            cmd_key: cmd_key.clone(),
        };
        guard.remove(&stale_key);
    }

    let mut search_dirs: Vec<PathBuf> = Vec::new();
    search_dirs.push(cwd.to_path_buf());
    // `cwd` is deduplicated out of the PATH walk below, so remember whether it is
    // also a PATH entry: then it must stay in a global entry's `prefix_dirs`.
    let mut cwd_in_path = false;
    if let Some(pv) = path_var {
        for seg in std::env::split_paths(pv) {
            if seg.as_os_str().is_empty() {
                continue;
            }
            let dir = if seg.is_absolute() { seg } else { cwd.join(seg) };
            if dir == cwd {
                cwd_in_path = true;
            }
            if !search_dirs.iter().any(|d| d == &dir) {
                search_dirs.push(dir);
            }
        }
    }

    let mut prefix_dirs: Vec<(PathBuf, Option<u128>)> = Vec::new();
    let mut found: Option<PathBuf> = None;
    for dir in &search_dirs {
        prefix_dirs.push((dir.clone(), dir_mtime_ns(dir)));
        let candidate = dir.join(cmd_name);
        if let Some(hit) = resolve_candidate_in_dir(&candidate, &exts) {
            found = Some(hit);
            break;
        }
    }

    let resolved = found.ok_or_else(|| format_command_not_found(&raw))?;

    {
        let mut guard = cache.write();
        if guard.len() >= 256 {
            guard.clear();
        }
        let is_global = resolved.parent() != Some(cwd) && !path_has_relative;
        let store_cwd = if is_global { String::new() } else { cwd_key };
        // Drop caller's `cwd` (index 0) from global `prefix_dirs` so deleting caller1's
        // directory does not spuriously invalidate global PATH hits for other cwds, unless
        // `cwd` is itself a PATH entry: a later executable dropped there shadows the hit
        // for every caller and must still invalidate the cached resolution.
        if is_global && !cwd_in_path && !prefix_dirs.is_empty() && prefix_dirs[0].0 == cwd {
            prefix_dirs.remove(0);
        }
        guard.insert(
            PathCacheKey {
                path_hash,
                pathext_key,
                cwd_key: store_cwd,
                cmd_key,
            },
            CachedPathEntry {
                resolved: resolved.clone(),
                prefix_dirs,
            },
        );
    }
    Ok(resolved)
}

/// Resolves ALL matching external executables across `cwd` and `PATH` (for `which -a`).
pub fn resolve_all_executables(
    cmd_name: &OsStr,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Vec<PathBuf> {
    let raw = cmd_name.to_string_lossy();
    if raw.is_empty() || raw.contains('\0') {
        return Vec::new();
    }
    let has_sep = raw.contains('/') || raw.contains('\\') || raw.contains(':');
    let exts = pathext_candidates(env);
    if has_sep {
        let p = PathBuf::from(raw.replace('/', "\\"));
        let candidate = if p.is_absolute() { p } else { cwd.join(p) };
        return resolve_candidate_in_dir(&candidate, &exts).into_iter().collect();
    }

    let path_var = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATH"))
        .map(|(_, v)| v.as_os_str());
    let mut search_dirs: Vec<PathBuf> = Vec::new();
    search_dirs.push(cwd.to_path_buf());
    if let Some(pv) = path_var {
        for seg in std::env::split_paths(pv) {
            if seg.as_os_str().is_empty() {
                continue;
            }
            let dir = if seg.is_absolute() { seg } else { cwd.join(seg) };
            if !search_dirs.iter().any(|d| d == &dir) {
                search_dirs.push(dir);
            }
        }
    }

    let mut out = Vec::new();
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    for dir in &search_dirs {
        let candidate = dir.join(cmd_name);
        let ext_lower = candidate
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| format!(".{}", e.to_ascii_lowercase()));
        let mut try_push = |p: PathBuf| {
            if p.is_file() {
                let key = p.to_string_lossy().to_ascii_lowercase();
                if seen.insert(key) {
                    out.push(p);
                }
            }
        };
        match ext_lower.as_deref() {
            Some(ext) if is_win32_runnable_ext(ext) => {
                try_push(candidate.clone());
                for pathext in &exts {
                    try_push(PathBuf::from(format!("{}{}", candidate.display(), pathext)));
                }
            }
            _ => {
                for pathext in &exts {
                    try_push(PathBuf::from(format!("{}{}", candidate.display(), pathext)));
                }
                if ext_lower.is_none() {
                    try_push(candidate);
                }
            }
        }
    }
    out
}

fn to_wide_null(s: &OsStr) -> Vec<u16> {
    s.encode_wide().chain(std::iter::once(0)).collect()
}

fn append_quoted_arg(out: &mut String, arg: &OsStr) {
    let s = arg.to_string_lossy();
    let needs_quotes = s.is_empty() || s.chars().any(|c| c == ' ' || c == '\t' || c == '"');
    if !needs_quotes {
        out.push_str(&s);
        return;
    }
    out.push('"');
    let mut backslashes = 0usize;
    for ch in s.chars() {
        if ch == '\\' {
            backslashes += 1;
        } else if ch == '"' {
            for _ in 0..(backslashes * 2 + 1) {
                out.push('\\');
            }
            out.push('"');
            backslashes = 0;
        } else {
            for _ in 0..backslashes {
                out.push('\\');
            }
            backslashes = 0;
            out.push(ch);
        }
    }
    for _ in 0..(backslashes * 2) {
        out.push('\\');
    }
    out.push('"');
}

fn has_embedded_nul(s: &OsStr) -> bool {
    s.encode_wide().any(|u| u == 0)
}

fn build_command_line(program: &Path, args: &[OsString]) -> Result<Vec<u16>, String> {
    if has_embedded_nul(program.as_os_str()) {
        return Err("program path contains embedded NUL".to_string());
    }
    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, program.as_os_str());
    for a in args {
        if has_embedded_nul(a.as_os_str()) {
            return Err("process argument contains embedded NUL".to_string());
        }
        cmdline.push(' ');
        append_quoted_arg(&mut cmdline, a);
    }
    let wide: Vec<u16> = cmdline.encode_utf16().chain(std::iter::once(0)).collect();
    if wide.len() > MAX_WIN32_CMDLINE_UTF16 {
        return Err(format!(
            "command line exceeds Win32 32,767 UTF-16 limit ({} units)",
            wide.len()
        ));
    }
    Ok(wide)
}

fn append_cmd_batch_arg(out: &mut String, arg: &OsStr) -> Result<(), String> {
    if has_embedded_nul(arg) {
        return Err("batch script argument contains embedded NUL".to_string());
    }
    let s = arg.to_string_lossy();
    if s.contains(['"', '\r', '\n', '\0']) {
        return Err(
            "batch (.cmd/.bat) script shim argument contains unsupported quote, newline, or NUL; invoke the underlying .exe directly or avoid embedded quotes"
                .to_string(),
        );
    }
    let has_cmd_meta = s
        .chars()
        .any(|c| matches!(c, '&' | '|' | '<' | '>' | '(' | ')' | '^' | '%' | '!'));
    let needs_quotes = s.is_empty()
        || has_cmd_meta
        || s.chars().any(|c| matches!(c, ' ' | '\t' | ';' | ',' | '='));
    if !needs_quotes {
        out.push_str(&s);
        return Ok(());
    }
    out.push('"');
    let mut backslashes = 0usize;
    for ch in s.chars() {
        if ch == '\\' {
            backslashes += 1;
        } else if ch == '%' {
            for _ in 0..backslashes {
                out.push('\\');
            }
            backslashes = 0;
            // Neutralize %VAR% expansion inside cmd.exe /d /s /c without altering downstream argv.
            out.push_str("%%cd:~,%");
        } else {
            for _ in 0..backslashes {
                out.push('\\');
            }
            backslashes = 0;
            out.push(ch);
        }
    }
    for _ in 0..(backslashes * 2) {
        out.push('\\');
    }
    out.push('"');
    Ok(())
}

fn build_cmd_batch_command_line(
    comspec: &Path,
    script: &Path,
    args: &[OsString],
) -> Result<Vec<u16>, String> {
    if has_embedded_nul(comspec.as_os_str()) || has_embedded_nul(script.as_os_str()) {
        return Err("batch script or comspec path contains embedded NUL".to_string());
    }
    let comspec_s = comspec.as_os_str().to_string_lossy();
    if comspec_s.contains(['"', '\r', '\n', '\0']) {
        return Err("comspec path contains invalid characters".to_string());
    }
    let script_s = script.as_os_str().to_string_lossy();
    if script_s.contains(['"', '\r', '\n', '\0']) {
        return Err("batch script path contains invalid characters".to_string());
    }
    let mut inner = String::new();
    append_cmd_batch_arg(&mut inner, script.as_os_str())?;
    if !inner.starts_with('"') {
        // Always quote the batch script path in the inner command line.
        let mut quoted = String::with_capacity(inner.len() + 2);
        quoted.push('"');
        quoted.push_str(&inner);
        quoted.push('"');
        inner = quoted;
    }
    for a in args {
        inner.push(' ');
        append_cmd_batch_arg(&mut inner, a)?;
    }

    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, comspec.as_os_str());
    cmdline.push_str(" /d /s /c \"");
    cmdline.push_str(&inner);
    cmdline.push('"');
    let utf16_chars = cmdline.encode_utf16().count();
    if utf16_chars > MAX_CMD_EXE_CHARS {
        return Err(format!(
            "batch command line exceeds cmd.exe 8,191-char limit ({utf16_chars} chars)"
        ));
    }
    let wide: Vec<u16> = cmdline.encode_utf16().chain(std::iter::once(0)).collect();
    if wide.len() > MAX_WIN32_CMDLINE_UTF16 {
        return Err(format!(
            "batch command line exceeds Win32 32,767 UTF-16 limit ({} units)",
            wide.len()
        ));
    }
    Ok(wide)
}

struct CachedEnvBlock {
    snapshot: Vec<(OsString, OsString)>,
    block: Arc<Vec<u16>>,
}

fn build_env_block_cached(env: &HashMap<OsString, OsString>) -> Arc<Vec<u16>> {
    if std::ptr::eq(env, cached_process_env_ref()) {
        static DEFAULT_ENV_BLOCK: OnceLock<Arc<Vec<u16>>> = OnceLock::new();
        return DEFAULT_ENV_BLOCK
            .get_or_init(|| Arc::new(build_env_block(env)))
            .clone();
    }
    static ENV_BLOCK_CACHE: OnceLock<parking_lot::Mutex<Option<CachedEnvBlock>>> = OnceLock::new();
    let cache = ENV_BLOCK_CACHE.get_or_init(|| parking_lot::Mutex::new(None));
    {
        let guard = cache.lock();
        if let Some(entry) = guard.as_ref() {
            if entry.snapshot.len() == env.len()
                && entry
                    .snapshot
                    .iter()
                    .all(|(k, v)| env.get(k).is_some_and(|ev| ev == v))
            {
                return entry.block.clone();
            }
        }
    }
    let built = Arc::new(build_env_block(env));
    let snapshot: Vec<(OsString, OsString)> = env
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    *cache.lock() = Some(CachedEnvBlock {
        snapshot,
        block: built.clone(),
    });
    built
}

fn build_env_block(env: &HashMap<OsString, OsString>) -> Vec<u16> {
    let mut dedup: HashMap<String, (OsString, OsString)> = HashMap::with_capacity(env.len());
    for (k, v) in env {
        let ks = k.to_string_lossy();
        let vs = v.to_string_lossy();
        if ks.is_empty() || ks.contains('\0') || vs.contains('\0') {
            continue;
        }
        // Windows reserves leading '=' (e.g. `=C:`), reject '=' anywhere else in the key.
        if ks.bytes().skip(1).any(|b| b == b'=') {
            continue;
        }
        let upper = ks.to_ascii_uppercase();
        dedup.insert(upper, (k.clone(), v.clone()));
    }
    let mut pairs: Vec<(String, OsString, OsString)> = dedup
        .into_iter()
        .map(|(upper, (k, v))| (upper, k, v))
        .collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0));

    let mut block: Vec<u16> = Vec::with_capacity(4096);
    for (_, k, v) in pairs {
        block.extend(k.encode_wide());
        block.push(b'=' as u16);
        block.extend(v.encode_wide());
        block.push(0);
    }
    if block.is_empty() {
        block.push(0);
    }
    block.push(0);
    block
}

fn create_pipe_pair() -> Result<(OwnedHandle, OwnedHandle), String> {
    let sa = SECURITY_ATTRIBUTES {
        nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: null_mut(),
        bInheritHandle: 0,
    };
    let mut read_h: HANDLE = null_mut();
    let mut write_h: HANDLE = null_mut();
    let ok = unsafe { CreatePipe(&mut read_h, &mut write_h, &sa, 64 * 1024) };
    if ok == 0 {
        return Err(format!("CreatePipe failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok((OwnedHandle(read_h), OwnedHandle(write_h)))
}

fn create_overlapped_pipe_pair() -> Result<(OwnedHandle, OwnedHandle, String), String> {
    let pid = std::process::id();
    let seq = PIPE_SEQ.fetch_add(1, Ordering::Relaxed);
    let rand = RandomState::new().build_hasher().finish();
    let pipe_name = format!(r"\\.\pipe\fastsh-{pid}-{seq}-{rand:016x}");
    let pipe_w = to_wide_null(OsStr::new(&pipe_name));

    let sa_server = SECURITY_ATTRIBUTES {
        nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: null_mut(),
        bInheritHandle: 0,
    };
    let server_raw = unsafe {
        CreateNamedPipeW(
            pipe_w.as_ptr(),
            PIPE_ACCESS_INBOUND | FILE_FLAG_OVERLAPPED | FILE_FLAG_FIRST_PIPE_INSTANCE,
            PIPE_TYPE_BYTE | PIPE_READMODE_BYTE | PIPE_WAIT | PIPE_REJECT_REMOTE_CLIENTS,
            1,
            64 * 1024,
            64 * 1024,
            0,
            &sa_server,
        )
    };
    if server_raw.is_null() || server_raw == INVALID_HANDLE_VALUE {
        return Err(format!("CreateNamedPipeW failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    let server = OwnedHandle(server_raw);

    let sa_client = SECURITY_ATTRIBUTES {
        nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: null_mut(),
        bInheritHandle: 1,
    };
    let client_raw = unsafe {
        CreateFileW(
            pipe_w.as_ptr(),
            GENERIC_WRITE,
            0,
            &sa_client,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            null_mut(),
        )
    };
    if client_raw.is_null() || client_raw == INVALID_HANDLE_VALUE {
        return Err(format!(
            "CreateFileW(pipe client) failed: OS error {}",
            unsafe { GetLastError() }
        ));
    }
    let client = OwnedHandle(client_raw);

    // Ensure the single pipe instance is connected before binding the server handle to IOCP.
    const ERROR_PIPE_CONNECTED_WIN32: u32 = 535;
    let conn_evt = create_manual_reset_event()?;
    let mut ov: OVERLAPPED = unsafe { std::mem::zeroed() };
    ov.hEvent = conn_evt.raw();
    let ok = unsafe { ConnectNamedPipe(server.raw(), &mut ov) };
    if ok == 0 {
        let err = unsafe { GetLastError() };
        if err != ERROR_PIPE_CONNECTED_WIN32 {
            if err == windows_sys::Win32::Foundation::ERROR_IO_PENDING {
                let mut dummy: u32 = 0;
                if unsafe { GetOverlappedResult(server.raw(), &ov, &mut dummy, 1) } == 0 {
                    return Err(format!(
                        "GetOverlappedResult(ConnectNamedPipe) failed: OS error {}",
                        unsafe { GetLastError() }
                    ));
                }
            } else {
                return Err(format!("ConnectNamedPipe failed: OS error {err}"));
            }
        }
    }

    Ok((server, client, pipe_name))
}

fn set_inheritable(handle: &OwnedHandle) -> Result<(), String> {
    let ok = unsafe { SetHandleInformation(handle.raw(), HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT) };
    if ok == 0 {
        return Err(format!("SetHandleInformation failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok(())
}

fn resolve_comspec(env: &HashMap<OsString, OsString>) -> PathBuf {
    env.iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("COMSPEC"))
        .map(|(_, v)| PathBuf::from(v))
        .unwrap_or_else(|| PathBuf::from(r"C:\Windows\System32\cmd.exe"))
}

fn resolve_direct_launch(
    program: &Path,
    args: &[OsString],
    env: &HashMap<OsString, OsString>,
) -> Result<(PathBuf, Vec<u16>), String> {
    let ext = program
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.to_ascii_lowercase())
        .unwrap_or_default();
    if ext == "cmd" || ext == "bat" {
        let comspec = resolve_comspec(env);
        let cmdline = build_cmd_batch_command_line(&comspec, program, args)?;
        Ok((comspec, cmdline))
    } else {
        Ok((program.to_path_buf(), build_command_line(program, args)?))
    }
}

fn build_cmd_raw_launch(
    command: &str,
    env: &HashMap<OsString, OsString>,
) -> Result<(PathBuf, Vec<u16>), String> {
    if command.contains(['\0', '\r', '\n']) {
        return Err("raw cmd command contains unsupported control newline/NUL".to_string());
    }
    let comspec = resolve_comspec(env);
    if has_embedded_nul(comspec.as_os_str())
        || comspec.to_string_lossy().contains(['"', '\r', '\n'])
    {
        return Err("comspec path contains invalid characters".to_string());
    }
    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, comspec.as_os_str());
    cmdline.push_str(" /d /s /c \"");
    cmdline.push_str(command);
    cmdline.push('"');
    let utf16_chars = cmdline.encode_utf16().count();
    if utf16_chars > MAX_CMD_EXE_CHARS {
        return Err(format!(
            "raw cmd command exceeds cmd.exe 8,191-char limit ({utf16_chars} chars)"
        ));
    }
    let cmdline_w: Vec<u16> = cmdline.encode_utf16().chain(std::iter::once(0)).collect();
    if cmdline_w.len() > MAX_WIN32_CMDLINE_UTF16 {
        return Err(format!(
            "raw cmd command exceeds Win32 32,767 UTF-16 limit ({} units)",
            cmdline_w.len()
        ));
    }
    Ok((comspec, cmdline_w))
}

/// Spawns an isolated Win32 process with `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`
/// and a dedicated `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` Job Object.
#[allow(dead_code)]
pub fn spawn_isolated(
    program: &Path,
    args: &[OsString],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    let (actual_prog, cmdline_w) = resolve_direct_launch(program, args, env)?;
    spawn_win32_process(&actual_prog, cmdline_w, cwd, env)
}

/// Spawns `cmd.exe /d /s /c "<raw_command>"` inside an isolated Job Object.
#[allow(dead_code)]
pub fn spawn_cmd_raw(
    command: &str,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    let (comspec, cmdline_w) = build_cmd_raw_launch(command, env)?;
    spawn_win32_process(&comspec, cmdline_w, cwd, env)
}

struct ChildStdioHandles {
    stdin_read: OwnedHandle,
    stdout_write: OwnedHandle,
    stderr_write: OwnedHandle,
}

fn spawn_into_job_with_stdio(
    actual_prog: &Path,
    mut cmdline_w: Vec<u16>,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    job: &OwnedHandle,
    stdio: ChildStdioHandles,
) -> Result<(OwnedHandle, u32), String> {
    let ChildStdioHandles {
        stdin_read,
        stdout_write,
        stderr_write,
    } = stdio;
    set_inheritable(&stdin_read)?;
    set_inheritable(&stdout_write)?;
    set_inheritable(&stderr_write)?;

    let inherit_list = [stdin_read.raw(), stdout_write.raw(), stderr_write.raw()];
    let mut attr_list = AttrListBuf::new_with_handle_list(&inherit_list)?;

    let is_python = actual_prog
        .file_stem()
        .and_then(|s| s.to_str())
        .map(|s| {
            let low = s.to_ascii_lowercase();
            low == "python" || low == "python3" || low == "pythonw" || low == "py"
        })
        .unwrap_or(false);
    let eff_env: Cow<'_, HashMap<OsString, OsString>> = if is_python {
        let has_utf8 = env
            .keys()
            .any(|k| k.to_string_lossy().eq_ignore_ascii_case("PYTHONUTF8"));
        let has_io = env
            .keys()
            .any(|k| k.to_string_lossy().eq_ignore_ascii_case("PYTHONIOENCODING"));
        if has_utf8 && has_io {
            Cow::Borrowed(env)
        } else {
            let mut cloned = env.clone();
            if !has_utf8 {
                cloned.insert(OsString::from("PYTHONUTF8"), OsString::from("1"));
            }
            if !has_io {
                cloned.insert(OsString::from("PYTHONIOENCODING"), OsString::from("utf-8"));
            }
            Cow::Owned(cloned)
        }
    } else {
        Cow::Borrowed(env)
    };

    let app_w = to_wide_null(actual_prog.as_os_str());
    let cwd_w = to_wide_null(cwd.as_os_str());
    let env_w = build_env_block_cached(eff_env.as_ref());

    let mut si_ex: STARTUPINFOEXW = unsafe { std::mem::zeroed() };
    si_ex.StartupInfo.cb = std::mem::size_of::<STARTUPINFOEXW>() as u32;
    si_ex.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    si_ex.StartupInfo.hStdInput = stdin_read.raw();
    si_ex.StartupInfo.hStdOutput = stdout_write.raw();
    si_ex.StartupInfo.hStdError = stderr_write.raw();
    si_ex.lpAttributeList = attr_list.as_mut_ptr();

    let mut pi: PROCESS_INFORMATION = unsafe { std::mem::zeroed() };

    let ok = unsafe {
        CreateProcessW(
            app_w.as_ptr(),
            cmdline_w.as_mut_ptr(),
            null(),
            null(),
            1, // bInheritHandles = TRUE (restricted to inherit_list via PROC_THREAD_ATTRIBUTE_HANDLE_LIST)
            EXTENDED_STARTUPINFO_PRESENT
                | CREATE_SUSPENDED
                | CREATE_NO_WINDOW
                | CREATE_UNICODE_ENVIRONMENT,
            env_w.as_ptr() as *const c_void,
            cwd_w.as_ptr(),
            (&raw const si_ex) as *const STARTUPINFOW,
            &mut pi,
        )
    };
    let create_err = if ok == 0 {
        unsafe { GetLastError() }
    } else {
        0
    };

    // Immediately drop parent copies of child pipe ends regardless of CreateProcessW outcome.
    drop(stdin_read);
    drop(stdout_write);
    drop(stderr_write);

    if ok == 0 {
        return Err(format!(
            "CreateProcessW('{}') failed: OS error {create_err}",
            actual_prog.display(),
        ));
    }

    let process = OwnedHandle(pi.hProcess);
    let thread_h = OwnedHandle(pi.hThread);
    let pid = pi.dwProcessId;

    if unsafe { AssignProcessToJobObject(job.raw(), process.raw()) } == 0 {
        let err = unsafe { GetLastError() };
        unsafe {
            TerminateProcess(process.raw(), 1);
        }
        return Err(format!("AssignProcessToJobObject failed: OS error {err}"));
    }

    if unsafe { ResumeThread(thread_h.raw()) } == u32::MAX {
        let err = unsafe { GetLastError() };
        unsafe {
            TerminateProcess(process.raw(), 1);
        }
        return Err(format!("ResumeThread failed: OS error {err}"));
    }
    drop(thread_h);

    Ok((process, pid))
}

fn create_kill_on_close_job() -> Result<OwnedHandle, String> {
    let job_raw = unsafe { CreateJobObjectW(null(), null()) };
    if job_raw.is_null() {
        return Err(format!("CreateJobObjectW failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    let job = OwnedHandle(job_raw);

    let mut limit_info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { std::mem::zeroed() };
    limit_info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    let ok = unsafe {
        SetInformationJobObject(
            job.raw(),
            JobObjectExtendedLimitInformation,
            (&raw const limit_info) as *const c_void,
            std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
        )
    };
    if ok == 0 {
        return Err(format!("SetInformationJobObject failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok(job)
}

#[allow(dead_code)]
fn spawn_win32_process(
    actual_prog: &Path,
    cmdline_w: Vec<u16>,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    let (stdin_read, stdin_write) = create_pipe_pair()?;
    let (stdout_read, stdout_write) = create_pipe_pair()?;
    let (stderr_read, stderr_write) = create_pipe_pair()?;
    let job = create_kill_on_close_job()?;
    let (process, pid) = spawn_into_job_with_stdio(
        actual_prog,
        cmdline_w,
        cwd,
        env,
        &job,
        ChildStdioHandles {
            stdin_read,
            stdout_write,
            stderr_write,
        },
    )?;

    Ok(SpawnedProcess {
        job,
        process,
        pid,
        stdin_write: Some(stdin_write),
        stdout_read: Some(stdout_read),
        stderr_read: Some(stderr_read),
    })
}

struct PipeReadSlot {
    handle: OwnedHandle,
    overlapped: Box<OVERLAPPED>,
    buf: Box<[u8; 16 * 1024]>,
    pending: bool,
    eof: bool,
}

// Safe because `overlapped` is heap-allocated and only accessed while owned by a single thread.
unsafe impl Send for PipeReadSlot {}

impl PipeReadSlot {
    fn new(handle: OwnedHandle) -> Self {
        Self {
            handle,
            overlapped: Box::new(unsafe { std::mem::zeroed() }),
            buf: Box::new([0u8; 16 * 1024]),
            pending: false,
            eof: false,
        }
    }

    fn issue_read(&mut self) -> bool {
        if self.eof || self.pending {
            return !self.eof;
        }
        unsafe {
            std::ptr::write_bytes(self.overlapped.as_mut() as *mut OVERLAPPED, 0, 1);
        }
        let mut bytes_read: u32 = 0;
        let ok = unsafe {
            ReadFile(
                self.handle.raw(),
                self.buf.as_mut_ptr(),
                self.buf.len() as u32,
                &mut bytes_read,
                self.overlapped.as_mut() as *mut OVERLAPPED,
            )
        };
        if ok != 0 {
            // Even when ReadFile completes synchronously, Windows still posts a completion packet
            // to the bound IOCP (since FILE_SKIP_COMPLETION_PORT_ON_SUCCESS is not set).
            self.pending = true;
            true
        } else {
            let err = unsafe { GetLastError() };
            if err == windows_sys::Win32::Foundation::ERROR_IO_PENDING {
                self.pending = true;
                true
            } else {
                self.eof = true;
                false
            }
        }
    }

    fn cancel_io(&mut self) {
        if self.pending && self.handle.is_valid() {
            unsafe {
                CancelIoEx(self.handle.raw(), self.overlapped.as_mut() as *mut OVERLAPPED);
            }
        }
    }
}

impl Drop for PipeReadSlot {
    fn drop(&mut self) {
        if self.pending && self.handle.is_valid() {
            unsafe {
                CancelIoEx(self.handle.raw(), self.overlapped.as_mut() as *mut OVERLAPPED);
                let mut transferred: u32 = 0;
                GetOverlappedResult(
                    self.handle.raw(),
                    self.overlapped.as_mut() as *const OVERLAPPED,
                    &mut transferred,
                    1,
                );
            }
            self.pending = false;
            self.eof = true;
        }
    }
}

struct AbortWaitCtx {
    iocp: HANDLE,
}

unsafe impl Send for AbortWaitCtx {}
unsafe impl Sync for AbortWaitCtx {}

unsafe extern "system" fn abort_wait_callback(ctx: *mut c_void, _timed_out: bool) {
    if !ctx.is_null() {
        let c = &*(ctx as *const AbortWaitCtx);
        if !c.iocp.is_null() && c.iocp != INVALID_HANDLE_VALUE {
            PostQueuedCompletionStatus(c.iocp, 0, IOCP_KEY_ABORT, null());
        }
    }
}

struct AbortWaitGuard {
    wait_handle: HANDLE,
    _ctx: Box<AbortWaitCtx>,
}

impl AbortWaitGuard {
    fn register(event: &OwnedHandle, iocp: &OwnedHandle) -> Option<Self> {
        if !event.is_valid() || !iocp.is_valid() {
            return None;
        }
        let ctx = Box::new(AbortWaitCtx { iocp: iocp.raw() });
        let ctx_ptr = (&*ctx) as *const AbortWaitCtx as *const c_void;
        let mut wait_handle: HANDLE = null_mut();
        let ok = unsafe {
            RegisterWaitForSingleObject(
                &mut wait_handle,
                event.raw(),
                Some(abort_wait_callback),
                ctx_ptr,
                INFINITE,
                WT_EXECUTEONLYONCE,
            )
        };
        if ok == 0 || wait_handle.is_null() {
            return None;
        }
        Some(Self {
            wait_handle,
            _ctx: ctx,
        })
    }
}

impl Drop for AbortWaitGuard {
    fn drop(&mut self) {
        if !self.wait_handle.is_null() {
            unsafe {
                // Wait for any in-flight threadpool callback before `_ctx` or `iocp` can be freed.
                UnregisterWaitEx(self.wait_handle, INVALID_HANDLE_VALUE);
            }
            self.wait_handle = null_mut();
        }
    }
}

/// Unified overlapped named-pipe + Job-IOCP child process driver used by `run_external` and `session.rs`.
pub(crate) struct ManagedChild {
    stdout_slot: Option<PipeReadSlot>,
    stderr_slot: Option<PipeReadSlot>,
    stdin_write: Option<OwnedHandle>,
    process: OwnedHandle,
    job: Arc<OwnedHandle>,
    iocp: OwnedHandle,
    pid: u32,
}

impl ManagedChild {
    pub(crate) fn spawn(
        program: &Path,
        args: &[OsString],
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
    ) -> Result<Self, String> {
        let (actual_prog, cmdline_w) = resolve_direct_launch(program, args, env)?;
        Self::spawn_inner(&actual_prog, cmdline_w, cwd, env)
    }

    pub(crate) fn spawn_cmd_raw(
        command: &str,
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
    ) -> Result<Self, String> {
        let (comspec, cmdline_w) = build_cmd_raw_launch(command, env)?;
        Self::spawn_inner(&comspec, cmdline_w, cwd, env)
    }

    fn spawn_inner(
        actual_prog: &Path,
        cmdline_w: Vec<u16>,
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
    ) -> Result<Self, String> {
        let iocp_raw = unsafe { CreateIoCompletionPort(INVALID_HANDLE_VALUE, null_mut(), 0, 1) };
        if iocp_raw.is_null() {
            return Err(format!(
                "CreateIoCompletionPort failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        let iocp = OwnedHandle(iocp_raw);

        let job = Arc::new(create_kill_on_close_job()?);
        let assoc = JOBOBJECT_ASSOCIATE_COMPLETION_PORT {
            CompletionKey: IOCP_KEY_JOB as *mut c_void,
            CompletionPort: iocp.raw(),
        };
        let assoc_ok = unsafe {
            SetInformationJobObject(
                job.raw(),
                JobObjectAssociateCompletionPortInformation,
                (&raw const assoc) as *const c_void,
                std::mem::size_of::<JOBOBJECT_ASSOCIATE_COMPLETION_PORT>() as u32,
            )
        };
        if assoc_ok == 0 {
            return Err(format!(
                "SetInformationJobObject(AssociateCompletionPort) failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }

        let (stdin_read, stdin_write) = create_pipe_pair()?;
        let (stdout_read, stdout_write, _) = create_overlapped_pipe_pair()?;
        let (stderr_read, stderr_write, _) = create_overlapped_pipe_pair()?;

        if unsafe { CreateIoCompletionPort(stdout_read.raw(), iocp.raw(), IOCP_KEY_STDOUT, 0) }
            .is_null()
        {
            return Err(format!(
                "CreateIoCompletionPort(stdout) failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        if unsafe { CreateIoCompletionPort(stderr_read.raw(), iocp.raw(), IOCP_KEY_STDERR, 0) }
            .is_null()
        {
            return Err(format!(
                "CreateIoCompletionPort(stderr) failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }

        let (process, pid) = spawn_into_job_with_stdio(
            actual_prog,
            cmdline_w,
            cwd,
            env,
            &job,
            ChildStdioHandles {
                stdin_read,
                stdout_write,
                stderr_write,
            },
        )?;

        Ok(Self {
            stdout_slot: Some(PipeReadSlot::new(stdout_read)),
            stderr_slot: Some(PipeReadSlot::new(stderr_read)),
            stdin_write: Some(stdin_write),
            process,
            job,
            iocp,
            pid,
        })
    }

    pub(crate) fn pid(&self) -> u32 {
        self.pid
    }

    pub(crate) fn job(&self) -> &Arc<JobHandle> {
        &self.job
    }

    pub(crate) fn take_stdin_write(&mut self) -> Option<OwnedHandle> {
        self.stdin_write.take()
    }

    pub(crate) fn drive(
        &mut self,
        mode: ChildMode,
        stdout_sink: &mut PipeSink,
        stderr_sink: &mut PipeSink,
        deadline: Option<Instant>,
        abort: (&AtomicBool, Option<&OwnedHandle>),
        mut hooks: ChildHooks<'_>,
    ) -> ChildOutcome {
        let (abort_flag, abort_event) = abort;
        let mut stdout_slot = self.stdout_slot.take().expect("stdout_slot");
        let mut stderr_slot = self.stderr_slot.take().expect("stderr_slot");

        if abort_flag.load(Ordering::Acquire) || deadline.is_some_and(|dl| Instant::now() >= dl) {
            unsafe {
                TerminateJobObject(self.job.raw(), 124);
                TerminateProcess(self.process.raw(), 124);
            }
            drop(stdout_slot);
            drop(stderr_slot);
            return ChildOutcome {
                exit_code: 124,
                reaped_helpers: 0,
                timed_out: true,
            };
        }

        let _abort_guard = abort_event.and_then(|ev| AbortWaitGuard::register(ev, &self.iocp));

        if !stdout_slot.issue_read() {
            hooks.notify_pipe_eof(true);
        }
        if !stderr_slot.issue_read() {
            hooks.notify_pipe_eof(false);
        }

        let mut primary_exited = false;
        let mut primary_exit_code: Option<i32> = None;
        let mut job_zero = false;
        let mut helper_pids: HashSet<u32> = HashSet::new();
        let mut reaped_helpers = 0usize;
        let mut reaped_done = false;
        let mut timed_out = false;
        let mut reap_deadline: Option<Instant> = None;
        let mut zero_fallback_deadline: Option<Instant> = None;

        loop {
            let pipes_done = stdout_slot.eof && stderr_slot.eof;
            let proc_done = match mode {
                ChildMode::OneShot => job_zero,
                ChildMode::Session => job_zero || (primary_exited && pipes_done),
            };
            if pipes_done && proc_done {
                break;
            }

            if abort_flag.load(Ordering::Acquire)
                || deadline.is_some_and(|dl| Instant::now() >= dl)
            {
                timed_out = true;
                break;
            }

            if mode == ChildMode::OneShot && primary_exited && !job_zero && !reaped_done {
                if !helper_pids.is_empty() {
                    let should_reap = pipes_done
                        || reap_deadline.is_some_and(|rdl| Instant::now() >= rdl);
                    if should_reap {
                        reaped_helpers = count_non_console_helpers(&helper_pids);
                        reaped_done = true;
                        reap_deadline = None;
                        unsafe {
                            TerminateJobObject(self.job.raw(), 1);
                        }
                    } else if reap_deadline.is_none() {
                        reap_deadline = Some(Instant::now() + Duration::from_millis(10));
                    }
                } else if zero_fallback_deadline.is_some_and(|zdl| Instant::now() >= zdl) {
                    reaped_done = true;
                    zero_fallback_deadline = None;
                    unsafe {
                        TerminateJobObject(self.job.raw(), 1);
                    }
                } else if zero_fallback_deadline.is_none() {
                    zero_fallback_deadline = Some(Instant::now() + Duration::from_millis(50));
                }
            }

            let next_dl = [deadline, reap_deadline, zero_fallback_deadline]
                .into_iter()
                .flatten()
                .min();
            let wait_ms = match next_dl {
                Some(dl) => compute_wait_ms(Some(dl), Instant::now()),
                None if _abort_guard.is_some() => INFINITE,
                None => 50,
            };

            let mut bytes_transferred: u32 = 0;
            let mut completion_key: usize = 0;
            let mut lp_overlapped: *mut OVERLAPPED = null_mut();
            let ok = unsafe {
                GetQueuedCompletionStatus(
                    self.iocp.raw(),
                    &mut bytes_transferred,
                    &mut completion_key,
                    &mut lp_overlapped,
                    wait_ms,
                )
            };

            if ok == 0 && lp_overlapped.is_null() {
                let err = unsafe { GetLastError() };
                if err == WAIT_TIMEOUT_WIN32 {
                    continue;
                }
                break;
            }

            match completion_key {
                IOCP_KEY_ABORT => {
                    timed_out = true;
                    break;
                }
                IOCP_KEY_JOB => {
                    let msg = bytes_transferred;
                    let msg_pid = (lp_overlapped as usize) as u32;
                    match msg {
                        JOB_OBJECT_MSG_NEW_PROCESS => {
                            if msg_pid != 0 && msg_pid != self.pid {
                                helper_pids.insert(msg_pid);
                            }
                        }
                        JOB_OBJECT_MSG_EXIT_PROCESS | JOB_OBJECT_MSG_ABNORMAL_EXIT_PROCESS => {
                            if msg_pid == self.pid {
                                if !primary_exited {
                                    primary_exited = true;
                                    let code = read_primary_exit_code(&self.process);
                                    primary_exit_code = Some(code);
                                    hooks.notify_primary_exit(code);
                                }
                            } else {
                                helper_pids.remove(&msg_pid);
                            }
                        }
                        JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO => {
                            job_zero = true;
                            helper_pids.clear();
                            reap_deadline = None;
                            zero_fallback_deadline = None;
                            if !primary_exited {
                                primary_exited = true;
                                let code = read_primary_exit_code(&self.process);
                                primary_exit_code = Some(code);
                                hooks.notify_primary_exit(code);
                            }
                        }
                        _ => {}
                    }
                }
                IOCP_KEY_STDOUT | IOCP_KEY_STDERR => {
                    let is_stdout = completion_key == IOCP_KEY_STDOUT;
                    let (slot, sink) = if is_stdout {
                        (&mut stdout_slot, &mut *stdout_sink)
                    } else {
                        (&mut stderr_slot, &mut *stderr_sink)
                    };
                    handle_pipe_packet(ok, bytes_transferred, is_stdout, slot, sink, &mut hooks, true);
                }
                _ => {}
            }
        }

        if timed_out {
            if !reaped_done {
                reaped_helpers = count_non_console_helpers(&helper_pids);
            }
            unsafe {
                TerminateJobObject(self.job.raw(), 124);
                TerminateProcess(self.process.raw(), 124);
            }
            stdout_slot.cancel_io();
            stderr_slot.cancel_io();

            // Bounded drain of cancelled/in-flight completions so OVERLAPPED buffers retire cleanly.
            let drain_dl = Instant::now() + Duration::from_millis(50);
            while stdout_slot.pending || stderr_slot.pending {
                let now = Instant::now();
                if now >= drain_dl {
                    break;
                }
                let mut bytes_transferred: u32 = 0;
                let mut completion_key: usize = 0;
                let mut lp_overlapped: *mut OVERLAPPED = null_mut();
                let ok = unsafe {
                    GetQueuedCompletionStatus(
                        self.iocp.raw(),
                        &mut bytes_transferred,
                        &mut completion_key,
                        &mut lp_overlapped,
                        compute_wait_ms(Some(drain_dl), now),
                    )
                };
                if ok == 0 && lp_overlapped.is_null() {
                    break;
                }
                if completion_key == IOCP_KEY_STDOUT || completion_key == IOCP_KEY_STDERR {
                    let is_stdout = completion_key == IOCP_KEY_STDOUT;
                    let (slot, sink) = if is_stdout {
                        (&mut stdout_slot, &mut *stdout_sink)
                    } else {
                        (&mut stderr_slot, &mut *stderr_sink)
                    };
                    handle_pipe_packet(ok, bytes_transferred, is_stdout, slot, sink, &mut hooks, false);
                }
            }
        }

        drop(_abort_guard);
        drop(stdout_slot);
        drop(stderr_slot);

        let exit_code = if timed_out {
            124
        } else {
            primary_exit_code.unwrap_or_else(|| read_primary_exit_code(&self.process))
        };

        ChildOutcome {
            exit_code,
            reaped_helpers,
            timed_out,
        }
    }
}

fn handle_pipe_packet(
    ok: i32,
    bytes_transferred: u32,
    is_stdout: bool,
    slot: &mut PipeReadSlot,
    sink: &mut PipeSink,
    hooks: &mut ChildHooks<'_>,
    reissue: bool,
) {
    slot.pending = false;
    if ok != 0 {
        if bytes_transferred == 0 {
            slot.eof = true;
            hooks.notify_pipe_eof(is_stdout);
        } else {
            let n = (bytes_transferred as usize).min(slot.buf.len());
            sink.push(&slot.buf[..n]);
            if reissue {
                if !slot.issue_read() {
                    hooks.notify_pipe_eof(is_stdout);
                }
            } else {
                slot.eof = true;
                hooks.notify_pipe_eof(is_stdout);
            }
        }
    } else {
        if bytes_transferred > 0 {
            let n = (bytes_transferred as usize).min(slot.buf.len());
            sink.push(&slot.buf[..n]);
        }
        slot.eof = true;
        hooks.notify_pipe_eof(is_stdout);
    }
}

fn read_primary_exit_code(process: &OwnedHandle) -> i32 {
    if !process.is_valid() {
        return 1;
    }
    unsafe {
        // Ensure kernel process object teardown has finalized exit code (avoids STILL_ACTIVE race).
        WaitForSingleObject(process.raw(), 50);
        let mut raw_code: u32 = 1;
        GetExitCodeProcess(process.raw(), &mut raw_code);
        raw_code as i32
    }
}

fn is_ignored_or_exited_helper_pid(pid: u32) -> bool {
    let h_raw = unsafe { OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid) };
    if h_raw.is_null() {
        // When a short-lived helper (e.g. conhost.exe) finishes tearing down before its
        // JOB_OBJECT_MSG_EXIT_PROCESS packet is popped from the IOCP, OpenProcess fails with
        // ERROR_INVALID_PARAMETER because the PID no longer exists.
        return unsafe { GetLastError() } == ERROR_INVALID_PARAMETER;
    }
    let proc_h = OwnedHandle(h_raw);
    let mut exit_code: u32 = 0;
    if unsafe { GetExitCodeProcess(proc_h.raw(), &mut exit_code) } == 0
        || exit_code != STILL_ACTIVE as u32
    {
        return true; // Already exited; don't count as a surviving helper.
    }
    let mut img_buf = [0u16; 1024];
    let mut img_len = img_buf.len() as u32;
    if unsafe { QueryFullProcessImageNameW(proc_h.raw(), 0, img_buf.as_mut_ptr(), &mut img_len) }
        != 0
    {
        let full = OsString::from_wide(&img_buf[..img_len as usize]);
        let base = Path::new(&full)
            .file_name()
            .and_then(|n| n.to_str())
            .map(|n| n.to_ascii_lowercase())
            .unwrap_or_default();
        if base == "conhost.exe" || base == "openconsole.exe" {
            return true;
        }
    } else if unsafe { GetExitCodeProcess(proc_h.raw(), &mut exit_code) } == 0
        || exit_code != STILL_ACTIVE as u32
    {
        return true; // Exited between the first check and image-name query.
    }
    false
}

fn count_non_console_helpers(helper_pids: &HashSet<u32>) -> usize {
    helper_pids
        .iter()
        .filter(|&&pid| !is_ignored_or_exited_helper_pid(pid))
        .count()
}

/// Reads bytes from a Win32 pipe handle up to `MAX_PIPE_CAPTURE_BYTES`, draining any excess until EOF.
#[allow(dead_code)]
pub fn read_pipe_to_end(handle: OwnedHandle) -> Vec<u8> {
    read_pipe_to_end_with_cap(handle, MAX_PIPE_CAPTURE_BYTES)
}

fn read_pipe_to_end_with_cap(handle: OwnedHandle, max_bytes: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf = [0u8; 16 * 1024];
    loop {
        let mut read_bytes: u32 = 0;
        let ok = unsafe {
            ReadFile(
                handle.raw(),
                buf.as_mut_ptr(),
                buf.len() as u32,
                &mut read_bytes,
                null_mut(),
            )
        };
        if ok == 0 || read_bytes == 0 {
            break;
        }
        let n = read_bytes as usize;
        if out.len() < max_bytes {
            let take = n.min(max_bytes - out.len());
            out.extend_from_slice(&buf[..take]);
        }
        // Keep draining excess bytes until EOF so the child process does not block on WriteFile.
    }
    out
}

/// Writes bytes to a Win32 pipe handle.
pub fn write_all_handle(handle: &OwnedHandle, mut data: &[u8]) -> Result<(), String> {
    while !data.is_empty() {
        let mut written: u32 = 0;
        let chunk = data.len().min(u32::MAX as usize) as u32;
        let ok = unsafe {
            WriteFile(
                handle.raw(),
                data.as_ptr(),
                chunk,
                &mut written,
                null_mut(),
            )
        };
        if ok == 0 {
            return Err(format!("WriteFile failed: OS error {}", unsafe {
                GetLastError()
            }));
        }
        if written == 0 {
            return Err("WriteFile wrote 0 bytes".to_string());
        }
        data = &data[written as usize..];
    }
    Ok(())
}

/// Runs an external Windows executable with overlapped named-pipe isolation, a Job-associated IOCP,
/// and deterministic `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO` draining.
#[allow(clippy::too_many_arguments)]
pub fn run_external<R: Read + Send + 'static>(
    program: &Path,
    args: &[OsString],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    stdin_reader: Option<R>,
    deadline: Option<Instant>,
    abort_flag: &AtomicBool,
    abort_event: Option<&OwnedHandle>,
) -> Result<ExternalResult, String> {
    run_external_with_cap(
        program,
        args,
        cwd,
        env,
        stdin_reader,
        deadline,
        abort_flag,
        abort_event,
        MAX_PIPE_CAPTURE_BYTES,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_external_with_cap<R: Read + Send + 'static>(
    program: &Path,
    args: &[OsString],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    stdin_reader: Option<R>,
    deadline: Option<Instant>,
    abort_flag: &AtomicBool,
    abort_event: Option<&OwnedHandle>,
    max_pipe_bytes: usize,
) -> Result<ExternalResult, String> {
    if abort_flag.load(Ordering::Relaxed) || deadline.is_some_and(|dl| Instant::now() >= dl) {
        return Ok(ExternalResult {
            stdout: Vec::new(),
            stderr: Vec::new(),
            exit_code: 124,
            reaped_helpers: 0,
            timed_out: true,
        });
    }

    let mut child = ManagedChild::spawn(program, args, cwd, env)?;
    let stdin_handle = child.take_stdin_write().expect("stdin_write");

    let stdin_thread = match stdin_reader {
        Some(mut reader) => Some(thread::spawn(move || {
            let mut buf = [0u8; 16 * 1024];
            loop {
                match reader.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if write_all_handle(&stdin_handle, &buf[..n]).is_err() {
                            break;
                        }
                    }
                }
            }
            drop(stdin_handle);
        })),
        None => {
            drop(stdin_handle);
            None
        }
    };

    let mut stdout_sink = PipeSink::capped(max_pipe_bytes);
    let mut stderr_sink = PipeSink::capped(max_pipe_bytes);
    let outcome = child.drive(
        ChildMode::OneShot,
        &mut stdout_sink,
        &mut stderr_sink,
        deadline,
        (abort_flag, abort_event),
        ChildHooks::default(),
    );

    // Dropping child triggers JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE and closes any remaining handles.
    drop(child);
    // Detach stdin_thread so an unclosed upstream pipe never deadlocks after child exit/timeout.
    drop(stdin_thread);

    Ok(ExternalResult {
        stdout: stdout_sink.take_bytes(),
        stderr: stderr_sink.take_bytes(),
        exit_code: outcome.exit_code,
        reaped_helpers: outcome.reaped_helpers,
        timed_out: outcome.timed_out,
    })
}

/// Inspects the Windows volume hosting `path` (e.g. `F:\`, `NTFS` vs `ReFS` Dev Drive).
pub fn inspect_volume(path: &Path) -> Option<(String, String, bool)> {
    let wide = to_wide_null(path.as_os_str());
    let mut root_buf = [0u16; 260];
    let ok = unsafe { GetVolumePathNameW(wide.as_ptr(), root_buf.as_mut_ptr(), root_buf.len() as u32) };
    if ok == 0 {
        return None;
    }
    let root_len = root_buf.iter().position(|&c| c == 0).unwrap_or(root_buf.len());
    let root_str = OsString::from_wide(&root_buf[..root_len])
        .to_string_lossy()
        .into_owned();

    let mut fs_buf = [0u16; 64];
    let ok2 = unsafe {
        GetVolumeInformationW(
            root_buf.as_ptr(),
            null_mut(),
            0,
            null_mut(),
            null_mut(),
            null_mut(),
            fs_buf.as_mut_ptr(),
            fs_buf.len() as u32,
        )
    };
    if ok2 == 0 {
        return Some((root_str, "Unknown".to_string(), false));
    }
    let fs_len = fs_buf.iter().position(|&c| c == 0).unwrap_or(fs_buf.len());
    let fs_name = OsString::from_wide(&fs_buf[..fs_len])
        .to_string_lossy()
        .into_owned();
    let is_refs = fs_name.eq_ignore_ascii_case("ReFS");
    Some((root_str, fs_name, is_refs))
}

/// Terminates a running Job Object immediately (used by `session.rs`).
pub fn terminate_job(job: &JobHandle, exit_code: u32) {
    if job.is_valid() {
        unsafe {
            TerminateJobObject(job.raw(), exit_code);
        }
    }
}

/// Waits indefinitely on a process handle and returns its exit code (compat helper).
#[allow(dead_code)]
pub fn wait_process_exit(process: &OwnedHandle) -> i32 {
    if !process.is_valid() {
        return 1;
    }
    unsafe {
        WaitForSingleObject(process.raw(), INFINITE);
        let mut code: u32 = 1;
        GetExitCodeProcess(process.raw(), &mut code);
        code as i32
    }
}

fn compute_wait_ms(deadline: Option<Instant>, now: Instant) -> u32 {
    match deadline {
        None => INFINITE,
        Some(dl) => {
            if now >= dl {
                0
            } else {
                let rem = dl.duration_since(now).as_millis();
                rem.max(1).min((u32::MAX - 1) as u128) as u32
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cmd_batch_arg_rejects_batbadbut_and_quotes_safe_spaces() {
        let comspec = Path::new(r"C:\Windows\System32\cmd.exe");
        let script = Path::new(r"C:\tools\demo.cmd");
        let bad_args = vec![OsString::from(r#"a"&calc.exe"#)];
        assert!(build_cmd_batch_command_line(comspec, script, &bad_args).is_err());

        let nl_args = vec![OsString::from("line1\nline2")];
        assert!(build_cmd_batch_command_line(comspec, script, &nl_args).is_err());

        let ok_args = vec![OsString::from("hello world"), OsString::from("--flag=1")];
        let wide = build_cmd_batch_command_line(comspec, script, &ok_args).unwrap();
        let text = String::from_utf16_lossy(&wide[..wide.len() - 1]);
        assert!(text.contains(r#"/d /s /c ""C:\tools\demo.cmd" "hello world" "--flag=1"""#));
    }

    #[test]
    fn env_block_dedups_case_insensitively_and_skips_invalid_eq() {
        let mut env = HashMap::new();
        env.insert(OsString::from("Path"), OsString::from("A"));
        env.insert(OsString::from("PATH"), OsString::from("B"));
        env.insert(OsString::from("BAD=KEY"), OsString::from("X"));
        env.insert(OsString::from("=C:"), OsString::from(r"C:\"));
        let block = build_env_block(&env);
        let decoded = String::from_utf16_lossy(&block);
        let entries: Vec<&str> = decoded.split('\0').filter(|s| !s.is_empty()).collect();
        assert_eq!(entries.iter().filter(|e| e.to_ascii_uppercase().starts_with("PATH=")).count(), 1);
        assert!(entries.contains(&"=C:=C:\\"));
        assert!(!entries.iter().any(|e| e.contains("BAD=KEY")));
    }

    #[test]
    fn resolve_executable_prefers_pathext_over_extensionless_shim() {
        let base = std::env::temp_dir().join(format!("fastsh_rw_pathext_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let bin = base.join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        std::fs::write(bin.join("tool"), "#!/bin/sh\n").unwrap();
        std::fs::write(bin.join("tool.cmd"), "@echo ok\r\n").unwrap();

        let mut env = HashMap::new();
        env.insert(OsString::from("PATHEXT"), OsString::from(".EXE;.CMD"));
        let resolved = resolve_executable(OsStr::new("bin/tool"), &base, &env).unwrap();
        assert_eq!(
            resolved.file_name().unwrap().to_string_lossy().to_ascii_lowercase(),
            "tool.cmd"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn sub_millisecond_deadline_clamps_wait_to_at_least_one_ms() {
        let now = Instant::now();
        let sub_ms = now + Duration::from_micros(250);
        assert_eq!(compute_wait_ms(Some(sub_ms), now), 1);
        assert_eq!(compute_wait_ms(Some(now), now), 0);
        assert_eq!(compute_wait_ms(None, now), INFINITE);
    }

    #[test]
    fn cmd_batch_blocks_cross_arg_batbadbut_neutralizes_percent_and_enforces_bounds() {
        let comspec = Path::new(r"C:\Windows\System32\cmd.exe");
        let script = Path::new(r"C:\tools\demo.cmd");

        // Cross-argument BatBadBut: arg1 ends with `"`, arg2 starts with `&`.
        let cross_arg = vec![OsString::from("foo\""), OsString::from("&calc.exe")];
        assert!(build_cmd_batch_command_line(comspec, script, &cross_arg).is_err());

        // Embedded NUL rejected in both batch and regular command lines.
        let mut nul_os = OsString::from("abc");
        nul_os.push("\0def");
        assert!(build_cmd_batch_command_line(comspec, script, std::slice::from_ref(&nul_os)).is_err());
        assert!(build_command_line(Path::new(r"C:\Windows\System32\cmd.exe"), &[nul_os]).is_err());

        // Neutralize %VAR% expansion inside cmd.exe /d /s /c.
        let pct_args = vec![OsString::from("%OS%")];
        let wide = build_cmd_batch_command_line(comspec, script, &pct_args).unwrap();
        let text = String::from_utf16_lossy(&wide[..wide.len() - 1]);
        assert!(!text.contains("\"%OS%\""), "unneutralized %OS% in {text}");
        assert!(text.contains("%%cd:~,%OS%%cd:~,%"), "expected %%cd:~,% neutralization in {text}");

        // Enforce cmd.exe 8,191-char bound and Win32 32,767 UTF-16 bound.
        let too_long_cmd = vec![OsString::from("a".repeat(8_200))];
        assert!(build_cmd_batch_command_line(comspec, script, &too_long_cmd).is_err());
        let too_long_win32 = vec![OsString::from("a".repeat(32_800))];
        assert!(build_command_line(Path::new(r"C:\tools\app.exe"), &too_long_win32).is_err());
    }

    #[test]
    fn cmd_batch_shim_executes_without_expanding_percent_vars() {
        let base = std::env::temp_dir().join(format!("fastsh_rw_pct_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let bat = base.join("echo_arg.cmd");
        std::fs::write(&bat, "@echo off\r\necho ARG=%1\r\n").unwrap();

        let env = cached_process_env();
        let abort = AtomicBool::new(false);
        let res = run_external::<std::io::Empty>(
            &bat,
            &[OsString::from("%OS%")],
            &base,
            &env,
            None,
            Some(Instant::now() + Duration::from_secs(5)),
            &abort,
            None,
        )
        .unwrap();
        let stdout = String::from_utf8_lossy(&res.stdout);
        assert_eq!(res.exit_code, 0);
        assert!(
            stdout.contains("%OS%") && !stdout.contains("Windows_NT"),
            "expected literal %OS% without expansion, got: {stdout:?}"
        );
        assert_eq!(res.reaped_helpers, 0);
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn count_non_console_helpers_ignores_exited_pids_and_counts_live_non_console_pids() {
        let mut set = HashSet::new();
        // Invalid/exited PID (not a multiple of 4, guaranteed absent on Windows) -> OpenProcess
        // returns ERROR_INVALID_PARAMETER and must NOT be counted as a surviving helper.
        set.insert(u32::MAX - 1);
        assert_eq!(count_non_console_helpers(&set), 0);

        // Current test binary is a live non-console process -> must be counted.
        set.insert(std::process::id());
        assert_eq!(count_non_console_helpers(&set), 1);
    }

    #[test]
    fn read_pipe_to_end_caps_buffer_and_drains_excess_cleanly() {
        let (read_h, write_h) = create_pipe_pair().unwrap();
        let writer = thread::spawn(move || {
            let chunk = vec![b'Z'; 4096];
            for _ in 0..8 {
                write_all_handle(&write_h, &chunk).unwrap();
            }
            drop(write_h);
        });
        let captured = read_pipe_to_end_with_cap(read_h, 1024);
        writer.join().expect("writer should finish draining without broken pipe");
        assert_eq!(captured.len(), 1024);
        assert!(captured.iter().all(|&b| b == b'Z'));
    }

    #[test]
    fn resolve_executable_filters_non_exec_honors_env_pathext_dotted_and_stale_cache() {
        let base = std::env::temp_dir().join(format!("fastsh_rw_res_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let dir1 = base.join("d1");
        let dir2 = base.join("d2");
        std::fs::create_dir_all(&dir1).unwrap();
        std::fs::create_dir_all(&dir2).unwrap();

        // Non-executable .js/.vbs must be skipped even if listed in PATHEXT.
        std::fs::write(dir2.join("widget.js"), "console.log(1);\n").unwrap();
        std::fs::write(dir2.join("widget.vbs"), "WScript.Echo 1\n").unwrap();
        std::fs::write(dir2.join("widget.cmd"), "@echo ok\r\n").unwrap();

        // Dotted shim foo.bar.cmd
        std::fs::write(dir2.join("foo.bar.cmd"), "@echo dotted\r\n").unwrap();

        // Both .exe and .cmd in dir2 to test per-command PATHEXT precedence
        std::fs::write(dir2.join("dual.exe"), b"MZ").unwrap();
        std::fs::write(dir2.join("dual.cmd"), "@echo cmd\r\n").unwrap();

        let path_val = std::env::join_paths([&dir1, &dir2]).unwrap();
        let mut env = HashMap::new();
        env.insert(OsString::from("PATH"), path_val.clone());
        env.insert(OsString::from("PATHEXT"), OsString::from(".JS;.VBS;.CMD;.EXE"));

        let w = resolve_executable(OsStr::new("widget"), &base, &env).unwrap();
        assert_eq!(w.file_name().unwrap().to_string_lossy().to_ascii_lowercase(), "widget.cmd");

        let d = resolve_executable(OsStr::new("foo.bar"), &base, &env).unwrap();
        assert_eq!(d.file_name().unwrap().to_string_lossy().to_ascii_lowercase(), "foo.bar.cmd");

        let dual_cmd = resolve_executable(OsStr::new("dual"), &base, &env).unwrap();
        assert_eq!(dual_cmd.file_name().unwrap().to_string_lossy().to_ascii_lowercase(), "dual.cmd");

        // Flip per-command PATHEXT to .EXE;.CMD -> must resolve dual.exe instead of dual.cmd
        env.insert(OsString::from("PATHEXT"), OsString::from(".EXE;.CMD"));
        let dual_exe = resolve_executable(OsStr::new("dual"), &base, &env).unwrap();
        assert_eq!(dual_exe.file_name().unwrap().to_string_lossy().to_ascii_lowercase(), "dual.exe");

        // Now shadow widget.cmd in earlier PATH dir1 and ensure stale PATH_CACHE is invalidated.
        thread::sleep(Duration::from_millis(20));
        std::fs::write(dir1.join("widget.cmd"), "@echo shadowed\r\n").unwrap();
        let w_shadowed = resolve_executable(OsStr::new("widget"), &base, &env).unwrap();
        assert_eq!(w_shadowed, dir1.join("widget.cmd"));

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn path_cache_keeps_cwd_prefix_dir_when_cwd_is_a_path_entry() {
        let base = std::env::temp_dir().join(format!("fastsh_rw_cwdpath_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let dir1 = base.join("d1");
        let dir2 = base.join("d2");
        let other = base.join("other");
        for d in [&dir1, &dir2, &other] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(dir2.join("cwdpathprobe.cmd"), "@echo d2\r\n").unwrap();

        let mut env = HashMap::new();
        env.insert(OsString::from("PATH"), std::env::join_paths([&dir1, &dir2]).unwrap());
        env.insert(OsString::from("PATHEXT"), OsString::from(".CMD;.EXE"));

        // Caller cwd == PATH entry dir1: the dir2 hit is cached as a global entry.
        let first = resolve_executable(OsStr::new("cwdpathprobe"), &dir1, &env).unwrap();
        assert_eq!(first, dir2.join("cwdpathprobe.cmd"));

        // A later shim in PATH dir1 shadows dir2 for every caller, including other cwds.
        thread::sleep(Duration::from_millis(20));
        std::fs::write(dir1.join("cwdpathprobe.cmd"), "@echo d1\r\n").unwrap();
        let shadowed = resolve_executable(OsStr::new("cwdpathprobe"), &other, &env).unwrap();
        assert_eq!(shadowed, dir1.join("cwdpathprobe.cmd"));

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn overlapped_named_pipe_is_unique_and_single_instance() {
        let (s1, c1, name1) = create_overlapped_pipe_pair().unwrap();
        let (s2, c2, name2) = create_overlapped_pipe_pair().unwrap();
        assert!(name1.starts_with(r"\\.\pipe\fastsh-"));
        assert!(name2.starts_with(r"\\.\pipe\fastsh-"));
        assert_ne!(name1, name2);

        // nMaxInstances = 1: a second CreateFileW on pipe 1 must fail while instance 1 is connected.
        let pipe1_w = to_wide_null(OsStr::new(&name1));
        let second = unsafe {
            CreateFileW(
                pipe1_w.as_ptr(),
                GENERIC_WRITE,
                0,
                null(),
                OPEN_EXISTING,
                FILE_ATTRIBUTE_NORMAL,
                null_mut(),
            )
        };
        assert_eq!(second, INVALID_HANDLE_VALUE);
        drop(c1);
        drop(s1);
        drop(c2);
        drop(s2);
    }

    #[test]
    fn managed_child_fast_exit_captures_large_output_completely_without_truncation() {
        let comspec = resolve_comspec(&cached_process_env());
        let env = cached_process_env();
        let abort = AtomicBool::new(false);
        let cwd = std::env::temp_dir();

        // Print 1500 lines (>100KB total across stdout + stderr) and exit immediately.
        let cmd = "for /L %i in (1,1,1500) do @(echo OUT_%i_0123456789ABCDEF0123456789ABCDEF & echo ERR_%i_0123456789ABCDEF 1>&2)";
        let res = run_external::<std::io::Empty>(
            &comspec,
            &[
                OsString::from("/d"),
                OsString::from("/c"),
                OsString::from(cmd),
            ],
            &cwd,
            &env,
            None,
            Some(Instant::now() + Duration::from_secs(10)),
            &abort,
            None,
        )
        .unwrap();

        assert_eq!(res.exit_code, 0);
        assert!(!res.timed_out);
        assert_eq!(res.reaped_helpers, 0);
        let stdout = String::from_utf8_lossy(&res.stdout);
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(stdout.contains("OUT_1_0123456789ABCDEF"));
        assert!(
            stdout.contains("OUT_1500_0123456789ABCDEF"),
            "missing tail stdout line (len={})",
            res.stdout.len()
        );
        assert!(stderr.contains("ERR_1_0123456789ABCDEF"));
        assert!(
            stderr.contains("ERR_1500_0123456789ABCDEF"),
            "missing tail stderr line (len={})",
            res.stderr.len()
        );
    }

    #[test]
    fn managed_child_pipe_sink_capped_drains_noisy_child_cleanly() {
        let comspec = resolve_comspec(&cached_process_env());
        let env = cached_process_env();
        let abort = AtomicBool::new(false);
        let cwd = std::env::temp_dir();

        let cmd = "for /L %i in (1,1,1000) do @(echo NOISY_OUT_%i_0123456789ABCDEF0123456789ABCDEF & echo NOISY_ERR_%i_0123456789ABCDEF0123456789ABCDEF 1>&2)";
        let res = run_external_with_cap::<std::io::Empty>(
            &comspec,
            &[
                OsString::from("/d"),
                OsString::from("/c"),
                OsString::from(cmd),
            ],
            &cwd,
            &env,
            None,
            Some(Instant::now() + Duration::from_secs(10)),
            &abort,
            None,
            2048,
        )
        .unwrap();

        assert_eq!(res.exit_code, 0);
        assert!(!res.timed_out);
        assert_eq!(res.stdout.len(), 2048);
        assert_eq!(res.stderr.len(), 2048);

        let mut sink = PipeSink::capped(8);
        sink.push(b"12345");
        assert!(!sink.was_truncated());
        sink.push(b"67890");
        assert!(sink.was_truncated());
        assert_eq!(sink.take_bytes(), b"12345678");

        // External PipeSink also trims an incomplete trailing UTF-8 sequence when truncated.
        let mut utf8_sink = PipeSink::capped(3);
        utf8_sink.push("a日".as_bytes());
        assert!(utf8_sink.was_truncated());
        assert_eq!(utf8_sink.take_bytes(), b"a");
    }

    #[test]
    fn managed_child_timeout_and_abort_event_cancel_cleanly() {
        let comspec = resolve_comspec(&cached_process_env());
        let env = cached_process_env();
        let cwd = std::env::temp_dir();

        // 1. Deadline timeout cancels pending overlapped I/O via CancelIoEx and kills job.
        let abort1 = AtomicBool::new(false);
        let t0 = Instant::now();
        let res1 = run_external::<std::io::Empty>(
            &comspec,
            &[
                OsString::from("/d"),
                OsString::from("/c"),
                OsString::from("ping -n 10 127.0.0.1 >nul"),
            ],
            &cwd,
            &env,
            None,
            Some(Instant::now() + Duration::from_millis(80)),
            &abort1,
            None,
        )
        .unwrap();
        assert!(res1.timed_out);
        assert_eq!(res1.exit_code, 124);
        assert!(t0.elapsed() < Duration::from_secs(2), "timeout took {:?}", t0.elapsed());

        // 2. abort_event wakes IOCP loop immediately with deadline = None.
        let abort2 = Arc::new(AtomicBool::new(false));
        let abort_ev = Arc::new(create_manual_reset_event().unwrap());
        let abort2_t = abort2.clone();
        let abort_ev_t = abort_ev.clone();
        let trigger = thread::spawn(move || {
            thread::sleep(Duration::from_millis(60));
            abort2_t.store(true, Ordering::Release);
            signal_event(&abort_ev_t);
        });
        let t1 = Instant::now();
        let res2 = run_external::<std::io::Empty>(
            &comspec,
            &[
                OsString::from("/d"),
                OsString::from("/c"),
                OsString::from("ping -n 10 127.0.0.1 >nul"),
            ],
            &cwd,
            &env,
            None,
            None,
            &abort2,
            Some(&abort_ev),
        )
        .unwrap();
        trigger.join().unwrap();
        assert!(res2.timed_out);
        assert_eq!(res2.exit_code, 124);
        assert!(t1.elapsed() < Duration::from_secs(2), "abort took {:?}", t1.elapsed());
    }

    #[test]
    fn managed_child_reaps_orphan_helper_via_job_iocp() {
        let comspec = resolve_comspec(&cached_process_env());
        let env = cached_process_env();
        let abort = AtomicBool::new(false);
        let cwd = std::env::temp_dir();

        let t0 = Instant::now();
        let res = run_external::<std::io::Empty>(
            &comspec,
            &[
                OsString::from("/d"),
                OsString::from("/c"),
                OsString::from("start /b ping -n 10 127.0.0.1 >nul & echo PRIMARY_OK"),
            ],
            &cwd,
            &env,
            None,
            Some(Instant::now() + Duration::from_secs(5)),
            &abort,
            None,
        )
        .unwrap();

        let stdout = String::from_utf8_lossy(&res.stdout);
        assert_eq!(res.exit_code, 0);
        assert!(!res.timed_out);
        assert!(stdout.contains("PRIMARY_OK"), "got stdout: {stdout:?}");
        assert!(
            res.reaped_helpers >= 1,
            "expected >=1 reaped helper, got {}",
            res.reaped_helpers
        );
        assert!(t0.elapsed() < Duration::from_secs(2), "orphan reap took {:?}", t0.elapsed());
    }

    #[test]
    fn build_env_block_cached_reuses_identical_and_rebuilds_on_change() {
        let mut env1 = HashMap::new();
        env1.insert(OsString::from("FASTSH_ENV_TEST_A"), OsString::from("1"));
        env1.insert(OsString::from("FASTSH_ENV_TEST_B"), OsString::from("two"));

        let b1 = build_env_block_cached(&env1);
        let b2 = build_env_block_cached(&env1);
        assert!(Arc::ptr_eq(&b1, &b2), "identical env map should reuse Arc block");

        let mut env2 = env1.clone();
        env2.insert(OsString::from("FASTSH_ENV_TEST_B"), OsString::from("changed"));
        let b3 = build_env_block_cached(&env2);
        assert!(!Arc::ptr_eq(&b1, &b3), "mutated env map must rebuild block");
        assert_ne!(*b1, *b3);
    }

    #[test]
    fn path_cache_local_cwd_shadows_global_hit() {
        let base = std::env::temp_dir().join(format!(
            "fastsh_path_shadow_{}",
            std::process::id()
        ));
        let dir_global = base.join("global_bin");
        let dir_cwd1 = base.join("cwd1");
        let dir_cwd2 = base.join("cwd2");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&dir_global).unwrap();
        std::fs::create_dir_all(&dir_cwd1).unwrap();
        std::fs::create_dir_all(&dir_cwd2).unwrap();

        let tool_name = "fastsh_shadow_probe_tool";
        let global_cmd = dir_global.join(format!("{tool_name}.cmd"));
        let local_cmd = dir_cwd2.join(format!("{tool_name}.cmd"));
        std::fs::write(&global_cmd, "@echo global\r\n").unwrap();
        std::fs::write(&local_cmd, "@echo local\r\n").unwrap();

        let mut env = HashMap::new();
        env.insert(OsString::from("PATH"), dir_global.as_os_str().to_os_string());
        env.insert(OsString::from("PATHEXT"), OsString::from(".CMD;.EXE"));

        // First lookup from cwd1 caches the global hit under store_cwd == "".
        let r1 = resolve_executable(OsStr::new(tool_name), &dir_cwd1, &env).unwrap();
        assert_eq!(
            r1.to_string_lossy().to_ascii_lowercase(),
            global_cmd.to_string_lossy().to_ascii_lowercase()
        );

        // Second lookup from cwd2 (which contains a local shadowing binary) must return cwd2's tool!
        let r2 = resolve_executable(OsStr::new(tool_name), &dir_cwd2, &env).unwrap();
        assert_eq!(
            r2.to_string_lossy().to_ascii_lowercase(),
            local_cmd.to_string_lossy().to_ascii_lowercase()
        );

        let _ = std::fs::remove_dir_all(&base);
    }
}
