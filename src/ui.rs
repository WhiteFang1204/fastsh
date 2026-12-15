use std::collections::hash_map::RandomState;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::hash::{BuildHasher, Hasher};
use std::io::{Read, Seek, SeekFrom, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
#[cfg(windows)]
use std::os::windows::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::install;
use crate::metrics::{self, TimeWindow};
use crate::output;
use crate::shell::{self, BatchJob};

const UI_HTML_TEMPLATE: &str = include_str!("ui.html");
const FAVICON_SVG: &str = r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="7" fill="#0D0F12"/><path d="M18 4L8 18h7l-1 10 10-14h-7l1-10z" fill="#10B981"/></svg>"##;
const MAX_HEADER_BYTES: usize = 16 * 1024;
const MAX_BODY_BYTES: usize = 64 * 1024;
const MAX_CONCURRENT_CONNS: usize = 32;
const MAX_REJECTED_LINGER: usize = 16;
const REQUEST_DEADLINE: Duration = Duration::from_secs(2);
const AGENT_STATUS_TTL: Duration = Duration::from_secs(15);
const MAX_LOCALE_FILES: usize = 32;
const MAX_LOCALE_SCAN_ENTRIES: usize = 128;
const MAX_LOCALE_DIR_ENTRIES: usize = 512;
const MAX_LOCALE_FILE_BYTES: u64 = 128 * 1024;
const MAX_LOCALE_NAME_CHARS: usize = 40;
const MAX_LOCALE_TAG_CHARS: usize = 32;
const MAX_LOCALE_STRING_CHARS: usize = 1024;
#[cfg(windows)]
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;

static TOKEN_SEQ: AtomicU64 = AtomicU64::new(1);

pub struct UiServerHandle {
    pub addr: SocketAddr,
    #[allow(dead_code)]
    pub token: String,
    pub last_activity_ms: Arc<AtomicU64>,
    pub goodbye_ms: Arc<AtomicU64>,
    #[cfg(test)]
    active: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    join: Option<JoinHandle<()>>,
}

impl UiServerHandle {
    pub fn stop_and_join(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(200));
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}

impl Drop for UiServerHandle {
    fn drop(&mut self) {
        self.stop_and_join();
    }
}

fn generate_csrf_token() -> String {
    let mix = |seed: u64| -> u64 {
        let mut h = RandomState::new().build_hasher();
        h.write_u64(seed);
        h.write_u32(std::process::id());
        h.write_u64(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos() as u64,
        );
        h.write_u64(TOKEN_SEQ.fetch_add(1, Ordering::Relaxed));
        h.finish()
    };
    format!("{:016x}{:016x}", mix(0x9e37_79b9_7f4a_7c15), mix(0xbf58_476d_1ce4_e5b9))
}

#[derive(Default)]
struct LedgerCache {
    initialized: bool,
    mtime: Option<SystemTime>,
    len: u64,
    parsed_offset: u64,
    events: Arc<Vec<metrics::MetricEvent>>,
    /// Identity of `events`' content: replaced with a fresh value from
    /// `next_ledger_generation` whenever `events` is replaced or mutated.
    /// Unlike an `Arc` pointer, a monotonic counter is never reused after a
    /// free, so equal generations always mean identical events.
    generation: u64,
}

static LEDGER_GENERATION: AtomicU64 = AtomicU64::new(1);

fn next_ledger_generation() -> u64 {
    LEDGER_GENERATION.fetch_add(1, Ordering::Relaxed)
}

struct AgentStatusCache {
    fetched_at: Instant,
    agents: Vec<install::AgentStatus>,
}

/// Everything a `/api/snapshot` response depends on. `now_bucket` (10 s)
/// bounds how stale the cached relative-time fields can get.
#[derive(PartialEq)]
struct SnapshotCacheKey {
    events_generation: u64,
    ledger_len: u64,
    ledger_mtime: Option<SystemTime>,
    window: TimeWindow,
    date_range: metrics::DateRange,
    client: Option<String>,
    project: Option<String>,
    alerts_since_ms: u64,
    agents: Vec<install::AgentStatus>,
    now_bucket: u64,
}

struct SnapshotCacheEntry {
    key: SnapshotCacheKey,
    json: Arc<Vec<u8>>,
}

struct UiServerState {
    bound_port: u16,
    csrf_token: String,
    locales_dir: PathBuf,
    ledger_path: PathBuf,
    ledger_cache: Mutex<LedgerCache>,
    agent_cache: Mutex<Option<AgentStatusCache>>,
    snapshot_cache: Mutex<Option<SnapshotCacheEntry>>,
    active: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    last_activity_ms: Arc<AtomicU64>,
    goodbye_ms: Arc<AtomicU64>,
}

fn parse_ledger_lines(slice: &[u8], out: &mut Vec<metrics::MetricEvent>) {
    for raw_line in slice.split(|&b| b == b'\n') {
        let trimmed_bytes = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
        let Ok(s) = std::str::from_utf8(trimmed_bytes) else {
            continue;
        };
        let t = s.trim();
        if t.is_empty() {
            continue;
        }
        if let Ok(ev) = serde_json::from_str::<metrics::MetricEvent>(t) {
            out.push(ev);
        }
    }
}

#[cfg(test)]
fn read_events_cached(path: &Path, cache: &Mutex<LedgerCache>) -> Arc<Vec<metrics::MetricEvent>> {
    read_events_cached_gen(path, cache).0
}

/// Cached incremental ledger read. Returns the events plus a generation that
/// is equal across calls only when the returned events are identical
/// (transient and uncached results always get a fresh generation).
fn read_events_cached_gen(
    path: &Path,
    cache: &Mutex<LedgerCache>,
) -> (Arc<Vec<metrics::MetricEvent>>, u64) {
    fn reset_events(guard: &mut LedgerCache) {
        if !guard.events.is_empty() {
            guard.events = Arc::new(Vec::new());
            guard.generation = next_ledger_generation();
        }
    }
    fn current(guard: &LedgerCache) -> (Arc<Vec<metrics::MetricEvent>>, u64) {
        (guard.events.clone(), guard.generation)
    }
    fn transient(events: Vec<metrics::MetricEvent>) -> (Arc<Vec<metrics::MetricEvent>>, u64) {
        (Arc::new(events), next_ledger_generation())
    }

    let meta = match fs::metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if let Ok(mut guard) = cache.lock() {
                guard.initialized = true;
                guard.mtime = None;
                guard.len = 0;
                guard.parsed_offset = 0;
                reset_events(&mut guard);
                return current(&guard);
            }
            return transient(Vec::new());
        }
        Err(_) => return transient(Vec::new()),
    };

    let mtime = meta.modified().ok();
    let len = meta.len();

    let Ok(mut guard) = cache.lock() else {
        return transient(metrics::read_events_from_path(path));
    };

    if guard.initialized && guard.len == len && mtime.is_some() && guard.mtime == mtime {
        return current(&guard);
    }

    if len == 0 {
        guard.initialized = true;
        guard.mtime = mtime;
        guard.len = 0;
        guard.parsed_offset = 0;
        reset_events(&mut guard);
        return current(&guard);
    }

    // Incremental tail read only when the file grew strictly past our committed offset;
    // any truncation, rotation, or same-length rewrite triggers a clean full reload.
    let can_tail = guard.initialized && len > guard.parsed_offset && len > guard.len;
    let start_offset = if can_tail {
        guard.parsed_offset
    } else {
        reset_events(&mut guard);
        guard.parsed_offset = 0;
        0
    };

    let Ok(mut file) = fs::File::open(path) else {
        return current(&guard);
    };
    let mut actual_start = if can_tail { start_offset } else { 0 };
    if start_offset > 0 && file.seek(SeekFrom::Start(start_offset)).is_err() {
        reset_events(&mut guard);
        guard.parsed_offset = 0;
        actual_start = 0;
        if file.seek(SeekFrom::Start(0)).is_err() {
            return current(&guard);
        }
    }

    let mut tail_buf = Vec::new();
    if file.read_to_end(&mut tail_buf).is_err() {
        return current(&guard);
    }
    if let Some(last_nl) = tail_buf.iter().rposition(|&b| b == b'\n') {
        let complete = &tail_buf[..=last_nl];
        let trailing = &tail_buf[last_nl + 1..];
        let events_mut = Arc::make_mut(&mut guard.events);
        parse_ledger_lines(complete, events_mut);
        guard.generation = next_ledger_generation();
        guard.parsed_offset = actual_start + (last_nl + 1) as u64;
        guard.initialized = true;
        guard.mtime = mtime;

        if trailing.is_empty() {
            guard.len = len;
            current(&guard)
        } else {
            // Keep `guard.len` behind `len` until the trailing partial line ends with `\n`.
            guard.len = guard.parsed_offset;
            let mut events = (*guard.events).clone();
            parse_ledger_lines(trailing, &mut events);
            transient(events)
        }
    } else {
        guard.initialized = true;
        guard.mtime = mtime;
        guard.len = guard.parsed_offset;
        let mut events = (*guard.events).clone();
        parse_ledger_lines(&tail_buf, &mut events);
        transient(events)
    }
}

fn inspect_agent_status_cached(
    cache: &Mutex<Option<AgentStatusCache>>,
    ttl: Duration,
) -> Vec<install::AgentStatus> {
    if let Ok(guard) = cache.lock() {
        if let Some(ref entry) = *guard {
            if entry.fetched_at.elapsed() < ttl {
                return entry.agents.clone();
            }
        }
    }
    let agents = install::inspect_agent_status();
    if let Ok(mut guard) = cache.lock() {
        *guard = Some(AgentStatusCache {
            fetched_at: Instant::now(),
            agents: agents.clone(),
        });
    }
    agents
}

#[derive(Debug, Clone, serde::Serialize)]
struct CustomLocalePack {
    code: String,
    name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    locale: Option<String>,
    strings: HashMap<String, String>,
}

fn default_locales_dir() -> PathBuf {
    if let Ok(p) = std::env::var("FASTSH_LOCALES_DIR") {
        let trimmed = p.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    if let Ok(local) = std::env::var("LOCALAPPDATA") {
        if !local.trim().is_empty() {
            return PathBuf::from(local).join("fastsh").join("locales");
        }
    }
    std::env::temp_dir().join("fastsh").join("locales")
}

fn is_valid_lang_code(stem: &str) -> bool {
    let bytes = stem.as_bytes();
    if bytes.len() < 2 || bytes.len() > 16 {
        return false;
    }
    if !bytes[0].is_ascii_alphabetic() {
        return false;
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'-' || *b == b'_')
    {
        return false;
    }
    let low = stem.to_ascii_lowercase();
    !matches!(
        low.as_str(),
        "__proto__" | "constructor" | "prototype" | "tostring" | "valueof" | "hasownproperty"
    )
}

fn is_reparse_point(meta: &fs::Metadata) -> bool {
    #[cfg(windows)]
    {
        (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
    }
    #[cfg(not(windows))]
    {
        meta.file_type().is_symlink()
    }
}

static KNOWN_EN_LOCALE_KEYS: OnceLock<HashSet<String>> = OnceLock::new();

fn known_en_locale_keys() -> &'static HashSet<String> {
    KNOWN_EN_LOCALE_KEYS.get_or_init(|| {
        let mut keys = HashSet::new();
        for single in [
            "unit.turn",
            "unit.cmd",
            "unit.command",
            "unit.batch",
            "unit.run",
            "unit.web",
        ] {
            keys.insert(single.to_string());
        }
        if let Some(start) = UI_HTML_TEMPLATE.find("\n    en: {") {
            let after_start = &UI_HTML_TEMPLATE[start + "\n    en: {".len()..];
            if let Some(end) = after_start.find("\n    },") {
                for line in after_start[..end].lines() {
                    let trimmed = line.trim();
                    if let Some(rest) = trimmed.strip_prefix('"') {
                        if let Some(q_end) = rest.find('"') {
                            let key = &rest[..q_end];
                            if rest[q_end + 1..].trim_start().starts_with(':') && !key.is_empty() {
                                keys.insert(key.to_string());
                            }
                        }
                    }
                }
            }
        }
        keys
    })
}

fn load_custom_locales_from_dir(dir: &Path) -> Vec<CustomLocalePack> {
    let Ok(dir_meta) = fs::symlink_metadata(dir) else {
        return Vec::new();
    };
    if !dir_meta.file_type().is_dir() || is_reparse_point(&dir_meta) {
        return Vec::new();
    }
    let Ok(read_dir) = fs::read_dir(dir) else {
        return Vec::new();
    };

    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    for entry in read_dir.take(MAX_LOCALE_DIR_ENTRIES).flatten() {
        let path = entry.path();
        let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
            continue;
        };
        if !ext.eq_ignore_ascii_case("json") {
            continue;
        }
        let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        if !is_valid_lang_code(stem) {
            continue;
        }
        entries.push((stem.to_ascii_lowercase(), path));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut seen_codes = HashSet::new();
    let mut packs = Vec::new();

    for (code, path) in entries.into_iter().take(MAX_LOCALE_SCAN_ENTRIES) {
        if packs.len() >= MAX_LOCALE_FILES {
            break;
        }
        if !seen_codes.insert(code.clone()) {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if !meta.file_type().is_file() || is_reparse_point(&meta) {
            continue;
        }
        let Ok(file) = fs::File::open(&path) else {
            continue;
        };
        let mut raw = Vec::new();
        if file
            .take(MAX_LOCALE_FILE_BYTES + 1)
            .read_to_end(&mut raw)
            .is_err()
        {
            continue;
        }
        if raw.len() as u64 > MAX_LOCALE_FILE_BYTES {
            continue;
        }
        let json_bytes = raw.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(&raw);
        let Ok(val) = serde_json::from_slice::<serde_json::Value>(json_bytes) else {
            continue;
        };
        let Some(obj) = val.as_object() else {
            continue;
        };
        let Some(strings_obj) = obj.get("strings").and_then(|v| v.as_object()) else {
            continue;
        };
        let allowed_keys = known_en_locale_keys();
        let mut strings = HashMap::new();
        for (k, v) in strings_obj {
            if matches!(k.as_str(), "__proto__" | "constructor" | "prototype") {
                continue;
            }
            if !allowed_keys.contains(k.as_str()) {
                continue;
            }
            if let Some(s) = v.as_str() {
                if s.chars().count() <= MAX_LOCALE_STRING_CHARS {
                    strings.insert(k.clone(), s.to_string());
                }
            }
        }
        if strings.is_empty() {
            continue;
        }
        let name = obj
            .get("name")
            .and_then(|v| v.as_str())
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.chars().take(MAX_LOCALE_NAME_CHARS).collect::<String>())
            .unwrap_or_else(|| code.to_ascii_uppercase());
        let locale = obj
            .get("locale")
            .and_then(|v| v.as_str())
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.chars().take(MAX_LOCALE_TAG_CHARS).collect::<String>());
        packs.push(CustomLocalePack {
            code,
            name,
            locale,
            strings,
        });
    }

    packs
}

fn escape_json_for_inline_script(raw_json: &str) -> String {
    let mut out = String::with_capacity(raw_json.len());
    for ch in raw_json.chars() {
        match ch {
            '<' => out.push_str("\\u003c"),
            '>' => out.push_str("\\u003e"),
            '&' => out.push_str("\\u0026"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            _ => out.push(ch),
        }
    }
    out
}

fn render_ui_html(token: &str, locales_dir: &Path) -> String {
    let packs = load_custom_locales_from_dir(locales_dir);
    let raw_json = serde_json::to_string(&packs).unwrap_or_else(|_| "[]".to_string());
    let safe_json = escape_json_for_inline_script(&raw_json);
    let savings_raw = serde_json::to_string(&metrics::DEFAULT_SAVINGS_CONFIG)
        .unwrap_or_else(|_| "null".to_string());
    let safe_savings = escape_json_for_inline_script(&savings_raw);
    UI_HTML_TEMPLATE
        .replace("__FASTSH_CSRF_TOKEN__", token)
        // Savings first: custom locale packs are user-authored text, so a pack
        // containing the literal savings placeholder must not be substituted.
        .replace("__FASTSH_SAVINGS_CONFIG__", &safe_savings)
        .replace("__FASTSH_CUSTOM_LOCALES__", &safe_json)
}

pub fn start_ui_server_background(
    port: u16,
    metrics_override: Option<PathBuf>,
) -> anyhow::Result<UiServerHandle> {
    let listener = TcpListener::bind(("127.0.0.1", port))?;
    let addr = listener.local_addr()?;
    let token = generate_csrf_token();
    let locales_dir = default_locales_dir();
    let ledger_path = metrics_override.unwrap_or_else(metrics::metrics_path);
    let stop = Arc::new(AtomicBool::new(false));
    let last_activity_ms = Arc::new(AtomicU64::new(0));
    let goodbye_ms = Arc::new(AtomicU64::new(0));

    let state = Arc::new(UiServerState {
        bound_port: addr.port(),
        csrf_token: token.clone(),
        locales_dir,
        ledger_path,
        ledger_cache: Mutex::new(LedgerCache::default()),
        agent_cache: Mutex::new(None),
        snapshot_cache: Mutex::new(None),
        active: Arc::new(AtomicUsize::new(0)),
        stop: stop.clone(),
        last_activity_ms: last_activity_ms.clone(),
        goodbye_ms: goodbye_ms.clone(),
    });
    #[cfg(test)]
    let active = state.active.clone();

    let join = thread::spawn(move || {
        serve_loop(listener, state);
    });

    Ok(UiServerHandle {
        addr,
        token,
        last_activity_ms,
        goodbye_ms,
        #[cfg(test)]
        active,
        stop,
        join: Some(join),
    })
}

fn find_chromium_app_browser() -> Option<PathBuf> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    for env_key in ["ProgramFiles(x86)", "ProgramFiles"] {
        if let Ok(base) = std::env::var(env_key) {
            candidates.push(PathBuf::from(&base).join("Microsoft").join("Edge").join("Application").join("msedge.exe"));
            candidates.push(PathBuf::from(&base).join("Google").join("Chrome").join("Application").join("chrome.exe"));
        }
    }
    if let Ok(local) = std::env::var("LOCALAPPDATA") {
        candidates.push(PathBuf::from(local).join("Google").join("Chrome").join("Application").join("chrome.exe"));
    }
    for p in candidates {
        if p.is_file() {
            return Some(p);
        }
    }
    which::which("msedge").ok().or_else(|| which::which("chrome").ok())
}

pub(crate) fn app_profile_dir() -> PathBuf {
    if let Ok(local) = std::env::var("LOCALAPPDATA") {
        if !local.trim().is_empty() {
            return PathBuf::from(local).join("fastsh").join("ui-profile");
        }
    }
    std::env::temp_dir().join("fastsh-ui-profile")
}

fn launch_ui_window(url: &str, force_browser: bool) -> Option<Child> {
    if !force_browser {
        if let Some(browser_exe) = find_chromium_app_browser() {
            let profile = app_profile_dir();
            let _ = std::fs::create_dir_all(&profile);
            let app_arg = format!("--app={url}");
            let profile_arg = format!("--user-data-dir={}", profile.display());
            if let Ok(child) = Command::new(browser_exe)
                .args([
                    app_arg.as_str(),
                    profile_arg.as_str(),
                    "--window-size=860,580",
                    "--no-first-run",
                    "--no-default-browser-check",
                    "--disable-features=Translate",
                ])
                .spawn()
            {
                return Some(child);
            }
        }
    }
    #[cfg(windows)]
    let mut cmd = Command::new("cmd");
    #[cfg(windows)]
    cmd.args(["/C", "start", ""]);
    #[cfg(target_os = "macos")]
    let mut cmd = Command::new("open");
    #[cfg(all(unix, not(target_os = "macos")))]
    let mut cmd = Command::new("xdg-open");
    cmd.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NO_WINDOW: u32 = 0x0800_0000;
        // `cmd /C` re-parses its tail: an unquoted `&` in the URL query would
        // split the command. Pass the URL as one explicitly quoted argument.
        cmd.raw_arg(format!("\"{url}\""));
        cmd.creation_flags(CREATE_NO_WINDOW);
    }
    #[cfg(not(windows))]
    {
        cmd.arg(url);
    }
    let _ = cmd.spawn();
    None
}

#[cfg(windows)]
#[link(name = "kernel32")]
extern "system" {
    fn GetConsoleProcessList(lpdw_process_list: *mut u32, dw_process_count: u32) -> u32;
    fn GetConsoleWindow() -> *mut core::ffi::c_void;
}

#[cfg(windows)]
#[link(name = "user32")]
extern "system" {
    fn ShowWindow(h_wnd: *mut core::ffi::c_void, n_cmd_show: i32) -> i32;
}

#[cfg(test)]
fn is_double_click_ui_disabled_val(v: &str) -> bool {
    install::env_flag_str_enabled(v)
}

#[cfg(windows)]
pub fn launched_by_explorer_double_click() -> bool {
    if install::env_flag_enabled("FASTSH_NO_DOUBLE_CLICK_UI") {
        return false;
    }
    let mut pids = [0u32; 4];
    let count = unsafe { GetConsoleProcessList(pids.as_mut_ptr(), pids.len() as u32) };
    count == 1
}

#[cfg(not(windows))]
pub fn launched_by_explorer_double_click() -> bool {
    false
}

#[cfg(windows)]
pub fn hide_console_window() {
    unsafe {
        let hwnd = GetConsoleWindow();
        if !hwnd.is_null() {
            ShowWindow(hwnd, 0);
        }
    }
}

#[cfg(not(windows))]
pub fn hide_console_window() {}

#[cfg(windows)]
pub fn spawn_detached_ui() -> std::io::Result<()> {
    use std::os::windows::process::CommandExt;
    const CREATE_NO_WINDOW: u32 = 0x0800_0000;
    const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;

    let exe = std::env::current_exe()?;
    Command::new(exe)
        .arg("ui")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .creation_flags(CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP)
        .spawn()?;
    Ok(())
}

#[cfg(not(windows))]
pub fn spawn_detached_ui() -> std::io::Result<()> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "detached ui launch is windows-only",
    ))
}

fn should_watchdog_stop(
    now: u64,
    started_ms: u64,
    last_activity_ms: u64,
    goodbye_ms: u64,
    child_exited: bool,
    goodbye_grace_ms: u64,
) -> bool {
    if goodbye_ms > 0
        && now.saturating_sub(goodbye_ms) >= goodbye_grace_ms
        && last_activity_ms <= goodbye_ms
    {
        return true;
    }
    if !child_exited {
        return false;
    }
    if last_activity_ms == 0 {
        now.saturating_sub(started_ms) > 60_000
    } else {
        now.saturating_sub(last_activity_ms) > 180_000
    }
}

fn spawn_ui_watchdog_with_timings(
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    activity: Arc<AtomicU64>,
    goodbye: Arc<AtomicU64>,
    mut app_child: Option<Child>,
    poll_interval: Duration,
    goodbye_grace_ms: u64,
) -> JoinHandle<()> {
    let started_ms = metrics::now_unix_ms();
    thread::spawn(move || {
        // In `--browser` or default-browser fallback mode (`app_child` is `None`), there is no
        // dedicated browser child process to wait on; rely on `/api/goodbye` and idle timeouts.
        let mut child_exited = app_child.is_none();
        loop {
            thread::sleep(poll_interval);
            if stop.load(Ordering::SeqCst) {
                break;
            }
            if !child_exited {
                if let Some(ref mut child) = app_child {
                    if matches!(child.try_wait(), Ok(Some(_)) | Err(_)) {
                        child_exited = true;
                    }
                }
            }
            let now = metrics::now_unix_ms();
            let last = activity.load(Ordering::Relaxed);
            let gb = goodbye.load(Ordering::Relaxed);
            if should_watchdog_stop(now, started_ms, last, gb, child_exited, goodbye_grace_ms) {
                stop.store(true, Ordering::SeqCst);
                let _ = TcpStream::connect_timeout(&addr, Duration::from_millis(200));
                break;
            }
        }
    })
}

#[allow(dead_code)]
pub fn run_ui_server(
    port: u16,
    no_open: bool,
    browser: bool,
    metrics_override: Option<PathBuf>,
) -> anyhow::Result<()> {
    run_ui_server_with_range(
        port,
        no_open,
        browser,
        metrics_override,
        metrics::DateRange::default(),
    )
}

pub fn run_ui_server_with_range(
    port: u16,
    no_open: bool,
    browser: bool,
    metrics_override: Option<PathBuf>,
    date_range: metrics::DateRange,
) -> anyhow::Result<()> {
    let mut handle = start_ui_server_background(port, metrics_override)?;
    let mut query_parts = Vec::new();
    if let Some(f) = date_range.from {
        query_parts.push(format!("from={f}"));
    }
    if let Some(t) = date_range.to {
        query_parts.push(format!("to={t}"));
    }
    let url = if query_parts.is_empty() {
        format!("http://127.0.0.1:{}/", handle.addr.port())
    } else {
        format!(
            "http://127.0.0.1:{}/?{}",
            handle.addr.port(),
            query_parts.join("&")
        )
    };
    println!("fastsh ui listening on {url} (Ctrl+C or close window to exit)");
    let _watchdog = if !no_open {
        let app_child = launch_ui_window(&url, browser);
        Some(spawn_ui_watchdog_with_timings(
            handle.addr,
            handle.stop.clone(),
            handle.last_activity_ms.clone(),
            handle.goodbye_ms.clone(),
            app_child,
            Duration::from_secs(1),
            3_000,
        ))
    } else {
        None
    };
    if let Some(j) = handle.join.take() {
        let _ = j.join();
    }
    Ok(())
}

struct ActiveConnGuard(Arc<AtomicUsize>);

impl Drop for ActiveConnGuard {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

fn drain_nonblocking(stream: &mut TcpStream) {
    let _ = stream.set_nonblocking(true);
    let mut buf = [0u8; 1024];
    for _ in 0..4 {
        match stream.read(&mut buf) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
    }
}

fn serve_loop(listener: TcpListener, state: Arc<UiServerState>) {
    let mut rejected_linger: VecDeque<TcpStream> = VecDeque::with_capacity(MAX_REJECTED_LINGER);
    for stream_res in listener.incoming() {
        if state.stop.load(Ordering::SeqCst) {
            break;
        }
        let Ok(mut stream) = stream_res else {
            continue;
        };
        if state.stop.load(Ordering::SeqCst) {
            break;
        }
        let _ = stream.set_read_timeout(Some(Duration::from_millis(800)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));

        if state.active.load(Ordering::SeqCst) < MAX_CONCURRENT_CONNS {
            state.active.fetch_add(1, Ordering::SeqCst);
            let active_c = state.active.clone();
            let state_c = state.clone();
            thread::spawn(move || {
                let _guard = ActiveConnGuard(active_c);
                handle_connection(&mut stream, &state_c);
            });
        } else {
            let _ = stream.set_write_timeout(Some(Duration::from_millis(200)));
            write_response(
                &mut stream,
                503,
                "Service Unavailable",
                "application/json",
                br#"{"error":"too many concurrent connections"}"#,
            );
            let _ = stream.shutdown(Shutdown::Write);
            drain_nonblocking(&mut stream);
            if rejected_linger.len() >= MAX_REJECTED_LINGER {
                if let Some(mut old) = rejected_linger.pop_front() {
                    drain_nonblocking(&mut old);
                }
            }
            rejected_linger.push_back(stream);
        }
        if state.stop.load(Ordering::SeqCst) {
            break;
        }
    }
    for mut s in rejected_linger {
        drain_nonblocking(&mut s);
    }
}

struct ParsedRequest {
    method: String,
    target: String,
    headers: HashMap<String, String>,
}

fn set_bounded_read_timeout(stream: &mut TcpStream, deadline: Instant) -> Result<(), &'static str> {
    let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
        return Err("request deadline exceeded");
    };
    if rem.is_zero() {
        return Err("request deadline exceeded");
    }
    let _ = stream.set_read_timeout(Some(rem.min(Duration::from_millis(800))));
    Ok(())
}

fn read_http_request(stream: &mut TcpStream) -> Result<ParsedRequest, &'static str> {
    let deadline = Instant::now() + REQUEST_DEADLINE;
    let mut buf = Vec::with_capacity(2048);
    let mut tmp = [0u8; 2048];
    let header_end;
    loop {
        set_bounded_read_timeout(stream, deadline)?;
        let n = stream.read(&mut tmp).map_err(|_| {
            if Instant::now() >= deadline {
                "request deadline exceeded"
            } else {
                "read timeout or error"
            }
        })?;
        if n == 0 {
            return Err("empty request");
        }
        buf.extend_from_slice(&tmp[..n]);
        if let Some(pos) = find_header_end(&buf) {
            header_end = pos;
            break;
        }
        if buf.len() > MAX_HEADER_BYTES {
            return Err("headers too large");
        }
        if Instant::now() >= deadline {
            return Err("request deadline exceeded");
        }
    }

    let hdr_bytes = &buf[..header_end];
    let hdr_str = std::str::from_utf8(hdr_bytes).map_err(|_| "invalid utf-8 headers")?;
    let mut lines = hdr_str.split("\r\n");
    let req_line = lines.next().ok_or("missing request line")?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next().ok_or("missing method")?.to_ascii_uppercase();
    let target = parts.next().ok_or("missing target")?.to_string();

    let mut headers = HashMap::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }

    let content_len: usize = headers
        .get("content-length")
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(0);
    if content_len > MAX_BODY_BYTES {
        return Err("body too large");
    }

    let body_already = buf.len().saturating_sub(header_end + 4);
    let mut remaining = content_len.saturating_sub(body_already);
    while remaining > 0 {
        set_bounded_read_timeout(stream, deadline)?;
        let to_read = remaining.min(tmp.len());
        let n = stream.read(&mut tmp[..to_read]).map_err(|_| {
            if Instant::now() >= deadline {
                "request deadline exceeded"
            } else {
                "body read failed"
            }
        })?;
        if n == 0 {
            return Err("unexpected EOF in body");
        }
        remaining -= n;
        if remaining > 0 && Instant::now() >= deadline {
            return Err("request deadline exceeded");
        }
    }

    Ok(ParsedRequest {
        method,
        target,
        headers,
    })
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

fn is_valid_loopback_host(host_hdr: Option<&str>, expected_port: u16) -> bool {
    let Some(raw) = host_hdr else {
        return false;
    };
    let h = raw.trim().to_ascii_lowercase();
    let with_port_ip = format!("127.0.0.1:{expected_port}");
    let with_port_name = format!("localhost:{expected_port}");
    h == with_port_ip || h == with_port_name || h == "127.0.0.1" || h == "localhost"
}

fn handle_connection(stream: &mut TcpStream, state: &UiServerState) {
    let req = match read_http_request(stream) {
        Ok(r) => r,
        Err(msg) => {
            let (code, reason) = if msg == "request deadline exceeded" {
                (408, "Request Timeout")
            } else {
                (400, "Bad Request")
            };
            write_response(stream, code, reason, "text/plain; charset=utf-8", msg.as_bytes());
            return;
        }
    };

    if !is_valid_loopback_host(
        req.headers.get("host").map(String::as_str),
        state.bound_port,
    ) {
        write_response(
            stream,
            403,
            "Forbidden",
            "application/json",
            br#"{"error":"forbidden host"}"#,
        );
        return;
    }

    let (path, query_str) = req
        .target
        .split_once('?')
        .map_or((req.target.as_str(), ""), |(p, q)| (p, q));

    if req.method == "POST" {
        let supplied = req.headers.get("x-fastsh-token").map(String::as_str);
        if supplied != Some(state.csrf_token.as_str()) {
            write_response(
                stream,
                403,
                "Forbidden",
                "application/json",
                br#"{"error":"missing or invalid X-Fastsh-Token"}"#,
            );
            return;
        }
    }

    match (req.method.as_str(), path) {
        ("GET", "/") => {
            state
                .last_activity_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            state.goodbye_ms.store(0, Ordering::Relaxed);
            let html = render_ui_html(&state.csrf_token, &state.locales_dir);
            write_response(
                stream,
                200,
                "OK",
                "text/html; charset=utf-8",
                html.as_bytes(),
            );
        }
        ("GET", "/favicon.svg") => {
            write_response(
                stream,
                200,
                "OK",
                "image/svg+xml",
                FAVICON_SVG.as_bytes(),
            );
        }
        ("GET", "/api/snapshot") => {
            state
                .last_activity_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            state.goodbye_ms.store(0, Ordering::Relaxed);
            let params = parse_query(query_str);
            let date_range = match metrics::DateRange::parse(
                params.get("from").map(String::as_str),
                params.get("to").map(String::as_str),
            ) {
                Ok(r) => r,
                Err(msg) => {
                    let body = serde_json::json!({ "error": msg }).to_string();
                    write_response(stream, 400, "Bad Request", "application/json", body.as_bytes());
                    return;
                }
            };
            let window = TimeWindow::parse(params.get("window").map(String::as_str).unwrap_or("24h"));
            let client = params.get("client").map(String::as_str);
            let project = params.get("project").map(String::as_str);
            let (events, events_generation) =
                read_events_cached_gen(&state.ledger_path, &state.ledger_cache);
            let alerts_since_ms = metrics::read_alerts_cleared_ms(&state.ledger_path);
            let agents = inspect_agent_status_cached(&state.agent_cache, AGENT_STATUS_TTL);
            let now_ms = metrics::now_unix_ms();
            let (ledger_len, ledger_mtime) = match fs::metadata(&state.ledger_path) {
                Ok(m) => (m.len(), m.modified().ok()),
                Err(_) => (0, None),
            };
            let key = SnapshotCacheKey {
                events_generation,
                ledger_len,
                ledger_mtime,
                window,
                date_range,
                client: client.map(ToOwned::to_owned),
                project: project.map(ToOwned::to_owned),
                alerts_since_ms,
                agents: agents.clone(),
                now_bucket: now_ms / 10_000,
            };
            // Dashboard polling re-requests identical snapshots: serve the
            // serialized JSON while nothing it depends on has changed.
            let cached_json = state.snapshot_cache.lock().ok().and_then(|guard| {
                guard
                    .as_ref()
                    .filter(|entry| entry.key == key)
                    .map(|entry| Arc::clone(&entry.json))
            });
            if let Some(json) = cached_json {
                write_response(stream, 200, "OK", "application/json", &json);
                return;
            }
            let snap = metrics::aggregate_with_date_range(
                &events,
                window,
                date_range,
                client,
                project,
                agents,
                now_ms,
                alerts_since_ms,
            );
            match serde_json::to_vec(&snap) {
                Ok(json) => {
                    let json = Arc::new(json);
                    if let Ok(mut guard) = state.snapshot_cache.lock() {
                        *guard = Some(SnapshotCacheEntry {
                            key,
                            json: Arc::clone(&json),
                        });
                    }
                    write_response(stream, 200, "OK", "application/json", &json)
                }
                Err(e) => {
                    let msg = format!("{{\"error\":\"{}\"}}", e);
                    write_response(stream, 500, "Internal Server Error", "application/json", msg.as_bytes());
                }
            }
        }
        ("POST", "/api/alerts/clear") => {
            state
                .last_activity_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            state.goodbye_ms.store(0, Ordering::Relaxed);
            let cleared_at = metrics::now_unix_ms();
            match metrics::clear_alerts_at_path(&state.ledger_path, cleared_at) {
                Ok(()) => {
                    let body = serde_json::json!({ "ok": true, "cleared_at": cleared_at }).to_string();
                    write_response(stream, 200, "OK", "application/json", body.as_bytes());
                }
                Err(e) => {
                    let body = serde_json::json!({ "ok": false, "error": e }).to_string();
                    write_response(stream, 500, "Internal Server Error", "application/json", body.as_bytes());
                }
            }
        }
        ("POST", "/api/selftest") => {
            state
                .last_activity_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            state.goodbye_ms.store(0, Ordering::Relaxed);
            match run_selftest_events(&state.ledger_path) {
                Ok(count) => {
                    let body = serde_json::json!({ "ok": true, "events_added": count }).to_string();
                    write_response(stream, 200, "OK", "application/json", body.as_bytes());
                }
                Err(e) => {
                    let body = serde_json::json!({ "ok": false, "error": e }).to_string();
                    write_response(stream, 500, "Internal Server Error", "application/json", body.as_bytes());
                }
            }
        }
        ("GET", "/api/ping") => {
            state
                .last_activity_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            state.goodbye_ms.store(0, Ordering::Relaxed);
            write_response(stream, 204, "No Content", "text/plain; charset=utf-8", b"");
        }
        ("POST", "/api/goodbye") => {
            state
                .goodbye_ms
                .store(metrics::now_unix_ms(), Ordering::Relaxed);
            write_response(stream, 200, "OK", "application/json", br#"{"ok":true}"#);
        }
        ("POST", "/api/stop") => {
            state.stop.store(true, Ordering::SeqCst);
            write_response(stream, 200, "OK", "application/json", br#"{"stopped":true}"#);
            let addr = SocketAddr::from(([127, 0, 0, 1], state.bound_port));
            let _ = TcpStream::connect_timeout(&addr, Duration::from_millis(200));
        }
        _ => {
            write_response(
                stream,
                404,
                "Not Found",
                "application/json",
                br#"{"error":"not found"}"#,
            );
        }
    }
}

fn run_selftest_events(ledger_path: &Path) -> Result<usize, String> {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| format!("runtime error: {e}"))?;

    let cwd_owned = std::env::current_dir()
        .ok()
        .map(|p| p.to_string_lossy().into_owned());
    let cwd_opt = cwd_owned.as_deref();

    let (ev1, ev2) = rt.block_on(async {
        let single_cmd = "echo fastsh self-test ok";
        let run_out = shell::run_command(single_cmd, cwd_opt, None)
            .await
            .map_err(|e| e.to_string())?;
        let fmt1 = output::format_capped_run_measured(
            &run_out,
            output::DEFAULT_RUN_MAX_OUTPUT_BYTES,
            false,
        );
        let ev1 = metrics::build_run_event("cli", "cli", single_cmd, cwd_opt, &run_out, &fmt1);

        let jobs = vec![
            BatchJob {
                id: Some("a".into()),
                cmd: "echo batch_1".into(),
                cwd: cwd_owned.clone(),
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
                reserve_output_bytes: None,
            },
            BatchJob {
                id: Some("b".into()),
                cmd: "echo batch_2".into(),
                cwd: cwd_owned.clone(),
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
                reserve_output_bytes: None,
            },
            BatchJob {
                id: Some("c".into()),
                cmd: "printf 'l1\\nl2\\nl3\\n' | wc -l".into(),
                cwd: cwd_owned.clone(),
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
                reserve_output_bytes: None,
            },
            BatchJob {
                id: Some("d".into()),
                cmd: "pwd".into(),
                cwd: cwd_owned.clone(),
                timeout_ms: None,
                after: vec!["c".into()],
                after_any: vec![],
                reserve_output_bytes: None,
            },
        ];
        let batch_out = shell::run_batch(jobs.clone(), None).await;
        let fmt2 = output::format_budgeted_batch_measured(
            &batch_out,
            &jobs,
            output::DEFAULT_BATCH_MAX_OUTPUT_BYTES,
            false,
        );
        let ev2 = metrics::build_batch_event("cli", "batch", &jobs, &batch_out, &fmt2);
        Ok::<_, String>((ev1, ev2))
    })?;

    metrics::record_event_to_path(ledger_path, &ev1);
    metrics::record_event_to_path(ledger_path, &ev2);
    Ok(2)
}

fn write_response(
    stream: &mut TcpStream,
    status_code: u16,
    reason: &str,
    content_type: &str,
    body: &[u8],
) {
    let head = format!(
        "HTTP/1.1 {status_code} {reason}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nX-Frame-Options: DENY\r\nContent-Security-Policy: frame-ancestors 'none'\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

fn parse_query(q: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for pair in q.split('&') {
        if pair.is_empty() {
            continue;
        }
        let (k, v) = pair.split_once('=').unwrap_or((pair, ""));
        map.insert(percent_decode(k), percent_decode(v));
    }
    map
}

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'+' {
            out.push(b' ');
            i += 1;
        } else if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(hex) = u8::from_str_radix(
                std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or(""),
                16,
            ) {
                out.push(hex);
                i += 3;
                continue;
            }
            out.push(bytes[i]);
            i += 1;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn send_raw_http(addr: SocketAddr, req: &str) -> (u16, String) {
        let mut s = TcpStream::connect(addr).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        s.write_all(req.as_bytes()).unwrap();
        s.flush().unwrap();
        let mut resp = Vec::new();
        let _ = s.read_to_end(&mut resp);
        let text = String::from_utf8_lossy(&resp).into_owned();
        let code = text
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|c| c.parse::<u16>().ok())
            .unwrap_or(0);
        let body = text
            .split_once("\r\n\r\n")
            .map(|(_, b)| b.to_string())
            .unwrap_or_default();
        (code, body)
    }

    #[test]
    fn http_rejects_non_loopback_host_and_missing_csrf_token_on_post() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-sec-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        // Evil DNS rebinding Host must be 403
        let (code_evil, _) = send_raw_http(
            srv.addr,
            "GET /api/snapshot HTTP/1.1\r\nHost: evil.attacker.com\r\n\r\n",
        );
        assert_eq!(code_evil, 403);

        // POST without X-Fastsh-Token must be 403
        let (code_no_tok, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/alerts/clear HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_no_tok, 403);

        // Wrong CSRF token must be 403
        let (code_bad_tok, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/alerts/clear HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: wrong\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_bad_tok, 403);

        // Root HTML omits wildcard CORS & embeds the CSRF token
        let (code_html, html_body) = send_raw_http(
            srv.addr,
            &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_html, 200);
        assert!(html_body.contains(&srv.token));
        assert!(!html_body.contains("__FASTSH_CSRF_TOKEN__"));

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn snapshot_endpoint_returns_valid_json_and_zero_nans_when_empty() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-empty-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        let (code, body) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?window=24h HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code, 200);
        assert!(!body.contains("NaN"));
        let val: serde_json::Value = serde_json::from_str(&body).unwrap();
        assert_eq!(val["total_ledger_events"], 0);
        assert_eq!(val["buckets"].as_array().unwrap().len(), 24);
        assert_eq!(val["savings_config"]["preset"], "gemini");
        assert!(val["agents"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a["id"] == "antigravity" && a["default_preset"] == "gemini"));

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn clear_alerts_endpoint_clears_alerts_without_wiping_history_and_reset_is_removed() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-clear-alerts-{}.jsonl", std::process::id()));
        let marker = metrics::alerts_cleared_path(&tmp);
        let _ = fs::remove_file(&tmp);
        let _ = fs::remove_file(&marker);

        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();
        let tok = srv.token.clone();

        // Trigger selftest to populate 2 real events, plus 3 failing events to trigger a failure_loop alert
        let (code_st, body_st) = send_raw_http(
            srv.addr,
            &format!("POST /api/selftest HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_st, 200, "selftest failed: {body_st}");
        let base_ts = metrics::now_unix_ms().saturating_sub(5_000);
        for i in 0..3u64 {
            metrics::record_event_to_path(
                &tmp,
                &metrics::MetricEvent {
                    v: 2,
                    ts: base_ts + i * 100,
                    client: "antigravity".to_string(),
                    project: "demo".to_string(),
                    tool: "run".to_string(),
                    dag: false,
                    jobs: 1,
                    builtin: 0,
                    external: 1,
                    failed: 1,
                    timed_out: 0,
                    reaped: 0,
                    web_hits: 0,
                    web_cached: 0,
                    ops: vec!["cargo".to_string()],
                    op_sig: "deadbeef1234".to_string(),
                    effective_raw_b: 512,
                    web_raw_b: 0,
                    sent_b: 512,
                    spilled: false,
                    host_spill_risk: false,
                    ms: 50,
                    slowest_ms: 50,
                    slowest_op: Some("cargo".to_string()),
                    ext: None,
                },
            );
        }
        assert_eq!(metrics::read_events_from_path(&tmp).len(), 5);

        // Snapshot shows 5 events, avoided turns, and at least the failure_loop alert
        let (code_s1, body_s1) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?window=24h HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_s1, 200);
        let v1: serde_json::Value = serde_json::from_str(&body_s1).unwrap();
        assert_eq!(v1["total_ledger_events"], 5);
        assert!(v1["totals"]["turns_avoided"].as_u64().unwrap() >= 3);
        assert!(
            v1["alerts"].as_array().unwrap().iter().any(|a| a["kind"] == "failure_loop"),
            "expected failure_loop alert before clear: {v1}"
        );

        // Removed /api/reset endpoint must return 404 even with a valid token
        let (code_old_rst, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/reset HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_old_rst, 404);

        // Authorized POST /api/alerts/clear clears alerts WITHOUT wiping history
        let (code_clr, body_clr) = send_raw_http(
            srv.addr,
            &format!("POST /api/alerts/clear HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_clr, 200, "clear alerts failed: {body_clr}");
        assert_eq!(metrics::read_events_from_path(&tmp).len(), 5);

        let (code_s2, body_s2) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?window=24h HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_s2, 200);
        let v2: serde_json::Value = serde_json::from_str(&body_s2).unwrap();
        assert_eq!(v2["total_ledger_events"], 5);
        assert_eq!(v2["totals"]["turns_avoided"], v1["totals"]["turns_avoided"]);
        assert_eq!(v2["totals"]["bytes_saved"], v1["totals"]["bytes_saved"]);
        assert!(
            v2["alerts"].as_array().unwrap().is_empty(),
            "expected 0 alerts after clear: {}",
            v2["alerts"]
        );

        // Authorized POST /api/stop exits cleanly
        let (code_stop, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/stop HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_stop, 200);

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
        let _ = fs::remove_file(&marker);
    }

    #[test]
    fn activity_timestamp_updates_on_snapshot_and_profile_dir_is_scoped() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-act-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        assert_eq!(srv.last_activity_ms.load(Ordering::Relaxed), 0);
        let (code, _) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?window=24h HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code, 200);
        assert!(srv.last_activity_ms.load(Ordering::Relaxed) > 0);

        let prof = app_profile_dir();
        assert!(prof.ends_with("ui-profile") || prof.ends_with("fastsh-ui-profile"));

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn idle_preconnect_socket_does_not_block_concurrent_snapshot() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-preconn-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        // Keep an idle TCP socket open (mimics Edge/Chromium speculative preconnect).
        let _idle_sock = TcpStream::connect(srv.addr).unwrap();

        let started = std::time::Instant::now();
        let (code, body) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?window=24h HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code, 200);
        assert!(started.elapsed() < Duration::from_millis(1000));
        assert!(body.contains("\"total_ledger_events\""));

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn goodbye_endpoint_requires_token_and_is_cleared_by_reload() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-bye-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();
        let tok = srv.token.clone();

        let (code_no_tok, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/goodbye HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_no_tok, 403);
        assert_eq!(srv.goodbye_ms.load(Ordering::Relaxed), 0);

        let (code_ok, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/goodbye HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_ok, 200);
        assert!(srv.goodbye_ms.load(Ordering::Relaxed) > 0);

        let (code_reload, _) = send_raw_http(
            srv.addr,
            &format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_reload, 200);
        assert_eq!(srv.goodbye_ms.load(Ordering::Relaxed), 0);

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn stop_endpoint_wakes_accept_loop_and_exits_promptly() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-stop-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();
        let tok = srv.token.clone();

        let (code, body) = send_raw_http(
            srv.addr,
            &format!("POST /api/stop HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code, 200);
        assert!(body.contains("stopped"));

        let t0 = std::time::Instant::now();
        let j = srv.join.take().expect("server join handle");
        j.join().unwrap();
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "server join stalled after /api/stop ({:?})",
            t0.elapsed()
        );
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn ui_html_exposes_language_selector_and_english_fallback_i18n() {
        assert!(UI_HTML_TEMPLATE.contains("id=\"langSel\""));
        assert!(UI_HTML_TEMPLATE.contains("const I18N = Object.assign(Object.create(null), {"));
        assert!(UI_HTML_TEMPLATE.contains("function tr(key, vars)"));
        assert!(UI_HTML_TEMPLATE.contains("I18N.en"));
        assert!(UI_HTML_TEMPLATE.contains("fastsh_lang"));
        assert!(UI_HTML_TEMPLATE.contains("__FASTSH_CUSTOM_LOCALES__"));
    }

    #[test]
    fn ui_html_localizes_replaceable_external_alert_in_every_builtin_locale() {
        // en, ja, zh each carry both keys; the retired ratio-based strings are gone.
        assert_eq!(UI_HTML_TEMPLATE.matches("\"alert.replaceable.title\":").count(), 3);
        assert_eq!(UI_HTML_TEMPLATE.matches("\"alert.replaceable.detail\":").count(), 3);
        assert!(!UI_HTML_TEMPLATE.contains("alert.externalDrag."));
        assert!(UI_HTML_TEMPLATE.contains("p.replaceable != null"));
    }

    #[test]
    fn custom_locales_loader_enforces_limits_schema_and_script_escaping() {
        let dir = std::env::temp_dir().join(format!("fastsh-locales-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // Valid custom locale + prototype/non-string/script-breakout edge cases
        fs::write(
            dir.join("ko.json"),
            r#"{"name":"한국어","locale":"ko-KR","strings":{"hdr.share":"공유","__proto__":"bad","bad_num":123,"hero.timeSaved":"</script><img src=x>"}}"#,
        )
        .unwrap();
        // Regional code preserved as lowercase stem
        fs::write(
            dir.join("zh-TW.json"),
            r#"{"name":"繁體中文","locale":"zh-TW","strings":{"hdr.share":"分享"}}"#,
        )
        .unwrap();
        // UTF-8 BOM-prefixed JSON (common from Notepad / PowerShell 5.1) loads cleanly
        fs::write(
            dir.join("de.json"),
            "\u{FEFF}{\"name\":\"Deutsch\",\"locale\":\"de-DE\",\"strings\":{\"hdr.share\":\"Teilen\"}}",
        )
        .unwrap();
        // Reserved JS keys and invalid filename stems, malformed JSON, flat JSON, and oversized file are skipped
        fs::write(dir.join("constructor.json"), r#"{"name":"Bad","strings":{"hdr.share":"x"}}"#).unwrap();
        fs::write(dir.join("prototype.json"), r#"{"name":"Bad","strings":{"hdr.share":"x"}}"#).unwrap();
        fs::write(dir.join("a.json"), r#"{"name":"Short","strings":{"hdr.share":"x"}}"#).unwrap();
        fs::write(dir.join("bad name.json"), r#"{"name":"Bad","strings":{"hdr.share":"x"}}"#).unwrap();
        fs::write(dir.join("broken.json"), "{not valid json").unwrap();
        fs::write(dir.join("flat.json"), r#"{"hdr.share":"flat"}"#).unwrap();
        let huge = format!(r#"{{"name":"Huge","strings":{{"hdr.share":"{}"}}}}"#, "a".repeat(140 * 1024));
        fs::write(dir.join("huge.json"), huge).unwrap();

        let packs = load_custom_locales_from_dir(&dir);
        assert_eq!(packs.len(), 3);
        assert_eq!(packs[0].code, "de");
        assert_eq!(packs[0].strings.get("hdr.share").map(String::as_str), Some("Teilen"));
        assert_eq!(packs[1].code, "ko");
        assert_eq!(packs[1].name, "한국어");
        assert_eq!(packs[1].locale.as_deref(), Some("ko-KR"));
        assert!(!packs[1].strings.contains_key("__proto__"));
        assert!(!packs[1].strings.contains_key("bad_num"));
        assert_eq!(packs[2].code, "zh-tw");

        let rendered = render_ui_html("tok123", &dir);
        assert!(!rendered.contains("__FASTSH_CUSTOM_LOCALES__"));
        assert!(!rendered.contains("</script><img"));
        assert!(rendered.contains("\\u003c/script\\u003e"));
        assert!(!rendered.contains(&dir.to_string_lossy().into_owned()));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn locale_pack_text_is_not_re_substituted_as_savings_placeholder() {
        let dir = std::env::temp_dir().join(format!(
            "fastsh-locales-placeholder-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("fr.json"),
            r#"{"name":"Placeholder","locale":"fr-FR","strings":{"hdr.share":"__FASTSH_SAVINGS_CONFIG__"}}"#,
        )
        .unwrap();

        let rendered = render_ui_html("tok", &dir);
        // The user-authored pack value survives verbatim inside the locales JSON...
        assert!(rendered.contains(r#""hdr.share":"__FASTSH_SAVINGS_CONFIG__""#));
        // ...and the real savings slot is still filled exactly once.
        assert_eq!(rendered.matches("\"shell_bytes_per_token\":3.3").count(), 1);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn custom_locales_filter_unknown_keys_and_ui_html_invariants_hold() {
        let dir = std::env::temp_dir().join(format!("fastsh-locales-filter-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        fs::write(
            dir.join("fr.json"),
            r#"{"name":"Français","locale":"fr-FR","strings":{"hdr.share":"Partager","unknown.injected.key":"should_not_appear","arbitraryPayload":"nope"}}"#,
        )
        .unwrap();

        let packs = load_custom_locales_from_dir(&dir);
        assert_eq!(packs.len(), 1);
        assert_eq!(packs[0].strings.get("hdr.share").map(String::as_str), Some("Partager"));
        assert!(!packs[0].strings.contains_key("unknown.injected.key"));
        assert!(!packs[0].strings.contains_key("arbitraryPayload"));

        let rendered = render_ui_html("tok", &dir);
        assert!(!rendered.contains("unknown.injected.key"));
        assert!(!rendered.contains("arbitraryPayload"));
        assert!(!rendered.contains("should_not_appear"));
        assert!(!rendered.contains("__FASTSH_SAVINGS_CONFIG__"));
        assert!(rendered.contains("\"shell_bytes_per_token\":3.3"));
        assert!(rendered.contains("\"web_bytes_per_token\":4.2"));

        // Verify ui.html P1 fixes & Wave 2 compression invariants
        assert!(!UI_HTML_TEMPLATE.contains("drawShareCard"));
        assert!(UI_HTML_TEMPLATE.contains("if ($(\"shareModal\").classList.contains(\"open\")) renderShareCard();"));
        assert!(UI_HTML_TEMPLATE.contains("traceIdBase(ev)"));
        assert!(UI_HTML_TEMPLATE.contains("if (!document.hidden && !st.pollingPaused) refresh(false);"));
        assert!(UI_HTML_TEMPLATE.contains("clientLabel(st.client)"));
        assert!(UI_HTML_TEMPLATE.contains("formatAlertText(a)"));
        assert!(UI_HTML_TEMPLATE.contains("alert.failureLoop.title"));
        assert!(UI_HTML_TEMPLATE.contains("snap?.agents"));
        assert!(!UI_HTML_TEMPLATE.contains("\"claude-desktop\": \"Claude Desktop\""));
        assert!(!UI_HTML_TEMPLATE.contains("if (cid === \"antigravity\") return \"gemini\""));
        assert!(UI_HTML_TEMPLATE.contains("/api/alerts/clear"));
        assert!(UI_HTML_TEMPLATE.contains("menu.clearAlerts"));
        assert!(UI_HTML_TEMPLATE.contains("savings_estimate"));
        assert!(UI_HTML_TEMPLATE.contains("inpShellBpt"));
        assert!(UI_HTML_TEMPLATE.contains("estMeasMapped"));
        assert!(UI_HTML_TEMPLATE.contains("overrideFlags"));
        assert!(UI_HTML_TEMPLATE.contains("href=\"/favicon.svg\""));
        assert!(UI_HTML_TEMPLATE.contains("preset_id"));
        assert!(UI_HTML_TEMPLATE.contains("\"est.mixed\""));
        assert!(!UI_HTML_TEMPLATE.contains("/api/reset"));
        assert!(!UI_HTML_TEMPLATE.contains("Reset ledger"));
        assert!(!UI_HTML_TEMPLATE.contains("Telemetry Ledger"));

        // Verify FASTSH_NO_DOUBLE_CLICK_UI semantics
        assert!(!is_double_click_ui_disabled_val(""));
        assert!(!is_double_click_ui_disabled_val("0"));
        assert!(!is_double_click_ui_disabled_val("false"));
        assert!(!is_double_click_ui_disabled_val("no"));
        assert!(!is_double_click_ui_disabled_val("off"));
        assert!(is_double_click_ui_disabled_val("1"));
        assert!(is_double_click_ui_disabled_val("true"));
        assert!(is_double_click_ui_disabled_val("yes"));
        assert!(is_double_click_ui_disabled_val(" ON "));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn http_headers_include_frame_guard_and_slowloris_hits_2s_deadline() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-hdr-deadline-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        // 1. Check security framing headers
        let mut s = TcpStream::connect(srv.addr).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        s.write_all(format!("GET / HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n").as_bytes())
            .unwrap();
        s.flush().unwrap();
        let mut resp = Vec::new();
        let _ = s.read_to_end(&mut resp);
        let text = String::from_utf8_lossy(&resp);
        let head = text.split("\r\n\r\n").next().unwrap_or("");
        assert!(head.contains("X-Frame-Options: DENY"), "missing X-Frame-Options: {head}");
        assert!(
            head.contains("Content-Security-Policy: frame-ancestors 'none'"),
            "missing frame-ancestors CSP: {head}"
        );

        // 2. Slow-drip request trickling 1 byte every 500ms must hit total 2s deadline (not reset per read)
        let mut slow = TcpStream::connect(srv.addr).unwrap();
        slow.set_read_timeout(Some(Duration::from_secs(4))).unwrap();
        slow.write_all(b"GET / HTTP/1.1\r\n").unwrap();
        slow.flush().unwrap();
        let start = Instant::now();
        for _ in 0..8 {
            thread::sleep(Duration::from_millis(450));
            if slow.write_all(b"X-Pad: a\r\n").is_err() {
                break;
            }
            let _ = slow.flush();
        }
        let mut slow_resp = Vec::new();
        let _ = slow.read_to_end(&mut slow_resp);
        let elapsed = start.elapsed();
        assert!(
            elapsed < Duration::from_millis(3600),
            "slowloris request exceeded total deadline ({elapsed:?})"
        );
        let slow_txt = String::from_utf8_lossy(&slow_resp);
        assert!(
            slow_txt.contains("408 Request Timeout") || slow_txt.contains("400 Bad Request") || slow_resp.is_empty(),
            "unexpected slowloris response: {slow_txt}"
        );

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn concurrency_cap_returns_503_without_stalling_accept_loop() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-503-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        // Hold 32 active connections open (not sending request headers yet)
        let mut held = Vec::with_capacity(MAX_CONCURRENT_CONNS);
        for _ in 0..MAX_CONCURRENT_CONNS {
            let s = TcpStream::connect(srv.addr).unwrap();
            held.push(s);
        }
        // Wait deterministically until the accept loop has admitted all 32 connections
        let wait_start = Instant::now();
        while srv.active.load(Ordering::SeqCst) < MAX_CONCURRENT_CONNS
            && wait_start.elapsed() < Duration::from_millis(600)
        {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(
            srv.active.load(Ordering::SeqCst),
            MAX_CONCURRENT_CONNS,
            "server did not accept all {MAX_CONCURRENT_CONNS} connections in time"
        );

        // 33rd connection must promptly receive 503 Service Unavailable
        let t0 = Instant::now();
        let (code, body) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code, 503, "expected 503 when active >= 32, body={body}");
        assert!(
            t0.elapsed() < Duration::from_millis(800),
            "503 response should not block accept loop ({:?})",
            t0.elapsed()
        );

        drop(held);
        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn ledger_cache_hits_on_unchanged_tails_appends_and_resets_on_truncation() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-ledger-cache-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let cache = Mutex::new(LedgerCache::default());

        // Missing file returns empty without error
        assert!(read_events_cached(&tmp, &cache).is_empty());

        let mk_ev = |ts: u64| metrics::MetricEvent {
            v: 1,
            ts,
            client: "cli".into(),
            project: "fastsh".into(),
            tool: "run".into(),
            ops: vec!["echo".into()],
            op_sig: "echo".into(),
            jobs: 1,
            builtin: 1,
            external: 0,
            failed: 0,
            timed_out: 0,
            reaped: 0,
            dag: false,
            web_hits: 0,
            web_cached: 0,
            effective_raw_b: 10,
            web_raw_b: 0,
            sent_b: 10,
            spilled: false,
            host_spill_risk: false,
            ms: 1,
            slowest_ms: 1,
            slowest_op: None,
            ext: None,
        };

        metrics::record_event_to_path(&tmp, &mk_ev(1000));
        let r1 = read_events_cached(&tmp, &cache);
        assert_eq!(r1.len(), 1);
        assert_eq!(r1[0].ts, 1000);

        // Unchanged (mtime, len) returns exact same Arc allocation
        let r2 = read_events_cached(&tmp, &cache);
        assert!(Arc::ptr_eq(&r1, &r2));

        // Append a second event -> incremental tail read picks it up
        metrics::record_event_to_path(&tmp, &mk_ev(2000));
        let r3 = read_events_cached(&tmp, &cache);
        assert_eq!(r3.len(), 2);
        assert_eq!(r3[1].ts, 2000);

        // Truncate/rewrite to a smaller event -> full reload drops old events
        fs::write(&tmp, format!("{}\n", serde_json::to_string(&mk_ev(3000)).unwrap())).unwrap();
        let r4 = read_events_cached(&tmp, &cache);
        assert_eq!(r4.len(), 1);
        assert_eq!(r4[0].ts, 3000);

        // Reset to empty -> clears cache
        fs::write(&tmp, b"").unwrap();
        let r5 = read_events_cached(&tmp, &cache);
        assert!(r5.is_empty());

        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn ledger_generation_changes_exactly_when_events_change() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-ledger-gen-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let cache = Mutex::new(LedgerCache::default());
        let line = |ts: u64| {
            format!(
                "{{\"v\":1,\"ts\":{ts},\"client\":\"cli\",\"project\":\"p\",\"tool\":\"run\",\"ops\":[],\"op_sig\":\"s\",\"jobs\":1,\"builtin\":1,\"external\":0,\"failed\":0,\"timed_out\":0,\"reaped\":0,\"dag\":false,\"web_hits\":0,\"web_cached\":0,\"effective_raw_b\":1,\"web_raw_b\":0,\"sent_b\":1,\"spilled\":false,\"host_spill_risk\":false,\"ms\":1,\"slowest_ms\":1}}\n"
            )
        };

        fs::write(&tmp, line(1000)).unwrap();
        let (e1, g1) = read_events_cached_gen(&tmp, &cache);
        assert_eq!(e1.len(), 1, "fixture line must parse as a MetricEvent");
        let (e2, g2) = read_events_cached_gen(&tmp, &cache);
        assert_eq!(g1, g2, "unchanged ledger keeps its generation");
        assert!(Arc::ptr_eq(&e1, &e2));

        // Drop every outstanding Arc so the allocator may reuse the address:
        // the generation must still differ (pointer identity would not).
        drop((e1, e2));
        fs::write(&tmp, format!("{}{}", line(1000), line(2000))).unwrap();
        let (e3, g3) = read_events_cached_gen(&tmp, &cache);
        assert_eq!(e3.len(), 2);
        assert!(g3 > g2, "appended events get a new, larger generation");

        // A trailing partial line yields a transient, never-reused generation.
        let mut f = fs::OpenOptions::new().append(true).open(&tmp).unwrap();
        f.write_all(b"{\"v\":1,\"ts\":3000").unwrap();
        drop(f);
        let (_, g4) = read_events_cached_gen(&tmp, &cache);
        let (_, g5) = read_events_cached_gen(&tmp, &cache);
        assert!(g4 != g3 && g5 != g4, "transient results are never cache-equal");

        let _ = fs::remove_file(&tmp);
        let (e6, g6) = read_events_cached_gen(&tmp, &cache);
        assert!(e6.is_empty());
        assert!(g6 > g5);
    }

    #[test]
    fn agent_status_cache_respects_ttl() {
        let cache = Mutex::new(None);
        let first = inspect_agent_status_cached(&cache, Duration::from_secs(15));
        assert!(!first.is_empty());
        {
            let guard = cache.lock().unwrap();
            assert!(guard.is_some());
        }
        // Within TTL: returns cached snapshot cleanly
        let second = inspect_agent_status_cached(&cache, Duration::from_secs(15));
        assert_eq!(first.len(), second.len());

        // Zero TTL forces refresh without error
        let third = inspect_agent_status_cached(&cache, Duration::ZERO);
        assert_eq!(first.len(), third.len());
    }

    #[test]
    fn browser_mode_watchdog_stops_server_via_goodbye_without_child_handle() {
        assert!(!should_watchdog_stop(10_000, 1_000, 9_500, 0, true, 3_000));
        assert!(!should_watchdog_stop(10_000, 1_000, 9_500, 8_500, true, 3_000));
        // Reload cleared/outdated goodbye (last_activity > goodbye) must NOT stop
        assert!(!should_watchdog_stop(15_000, 1_000, 12_000, 11_000, true, 3_000));
        // Goodbye expired with no newer activity -> stop
        assert!(should_watchdog_stop(15_000, 1_000, 11_000, 11_000, true, 3_000));
        // Idle exit when browser closed silently
        assert!(should_watchdog_stop(62_000, 1_000, 0, 0, true, 3_000));
        assert!(should_watchdog_stop(190_000, 1_000, 5_000, 0, true, 3_000));

        // Live end-to-end test simulating `--browser` mode (`app_child = None`)
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-browser-wd-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();
        let tok = srv.token.clone();

        let wd = spawn_ui_watchdog_with_timings(
            srv.addr,
            srv.stop.clone(),
            srv.last_activity_ms.clone(),
            srv.goodbye_ms.clone(),
            None,
            Duration::from_millis(25),
            60,
        );

        let (code_ping, _) = send_raw_http(
            srv.addr,
            &format!("GET /api/ping HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_ping, 204);

        let (code_gb, _) = send_raw_http(
            srv.addr,
            &format!("POST /api/goodbye HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Fastsh-Token: {tok}\r\nContent-Length: 0\r\n\r\n"),
        );
        assert_eq!(code_gb, 200);

        let t0 = Instant::now();
        wd.join().unwrap();
        srv.join.take().unwrap().join().unwrap();
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "--browser watchdog took too long to stop server ({:?})",
            t0.elapsed()
        );
        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn snapshot_endpoint_validates_date_range_params_and_ui_has_localized_picker() {
        let tmp = std::env::temp_dir().join(format!("fastsh-ui-dates-{}.jsonl", std::process::id()));
        let _ = fs::remove_file(&tmp);
        let mut srv = start_ui_server_background(0, Some(tmp.clone())).unwrap();
        let port = srv.addr.port();

        let (code_bad_fmt, body_bad_fmt) = send_raw_http(
            srv.addr,
            &format!("GET /api/snapshot?from=2026/01/01 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"),
        );
        assert_eq!(code_bad_fmt, 400);
        let v_fmt: serde_json::Value = serde_json::from_str(&body_bad_fmt).unwrap();
        assert!(v_fmt["error"].as_str().unwrap().contains("YYYY-MM-DD"));

        let (code_inverted, body_inverted) = send_raw_http(
            srv.addr,
            &format!(
                "GET /api/snapshot?from=2026-06-10&to=2026-06-01 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"
            ),
        );
        assert_eq!(code_inverted, 400);
        let v_inv: serde_json::Value = serde_json::from_str(&body_inverted).unwrap();
        assert!(v_inv["error"].as_str().unwrap().contains("after"));

        let (code_ok, body_ok) = send_raw_http(
            srv.addr,
            &format!(
                "GET /api/snapshot?from=2026-06-01&to=2026-06-03 HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n\r\n"
            ),
        );
        assert_eq!(code_ok, 200);
        let v_ok: serde_json::Value = serde_json::from_str(&body_ok).unwrap();
        assert_eq!(v_ok["window"], "custom");
        assert_eq!(v_ok["from_date"], "2026-06-01");
        assert_eq!(v_ok["to_date"], "2026-06-03");
        assert_eq!(v_ok["buckets"].as_array().unwrap().len(), 3);

        // UI template exposes localized date-range keys (not hardcoded non-English labels)
        assert!(UI_HTML_TEMPLATE.contains("data-i18n=\"date.from\""));
        assert!(UI_HTML_TEMPLATE.contains("data-i18n=\"date.to\""));
        assert!(UI_HTML_TEMPLATE.contains("data-i18n=\"date.apply\""));
        assert!(UI_HTML_TEMPLATE.contains("data-i18n=\"date.reset\""));

        srv.stop_and_join();
        let _ = fs::remove_file(&tmp);
    }
}
