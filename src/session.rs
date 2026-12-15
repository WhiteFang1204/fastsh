use std::collections::{HashMap, VecDeque};
use std::ffi::{OsStr, OsString};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, TryLockError, WaitTimeoutResult};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use deno_task_shell::parser::{self, CommandInner, PipelineInner, Sequence, Word, WordPart};
use grep_matcher::Matcher;
use grep_regex::{RegexMatcher, RegexMatcherBuilder};

use crate::output;
use crate::runner::{self, ChildHooks, ChildMode, ManagedChild, OwnedHandle, PipeSink};
use crate::shell::{self, BatchJob};
use crate::workspace_cache;

const MAX_SESSION_BUF_BYTES: usize = 1024 * 1024;
const EOF_DRAIN_GRACE_MS: u64 = 100;
const MAX_SESSIONS: usize = 32;
const REGEX_SCAN_OVERLAP_BYTES: usize = 2048;
/// Re-scan bound for `wait_for` regexes that can match `\n` (multi-line patterns such as `\r?\n`,
/// `\s+`, `(?s).*`, or CRLF `^`/`$` anchors): a match is found when it starts within this many
/// bytes before the newest output chunk. Keeps each incremental window O(1) in buffer size.
const REGEX_SCAN_MULTILINE_OVERLAP_BYTES: usize = 16 * 1024;
/// Compiled `wait_for` regexes kept per `SessionManager` (cleared wholesale when full).
const WAIT_FOR_CACHE_MAX: usize = 32;
/// Longer `wait_for` patterns are compiled per call and never cached.
const WAIT_FOR_CACHE_MAX_PATTERN_BYTES: usize = 1024;
/// Error for inline `KEY=VAL` prefixes that would reach the raw cmd.exe fallback (#133).
const ENV_ASSIGN_CMD_FALLBACK_ERR: &str = "session command combines inline `KEY=VAL` env assignments with shell redirection or operators (not supported by cmd.exe fallback); pass env vars without redirection/operators (stdout/stderr are already captured by session)";

fn lock_unpoisoned<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn wait_timeout_unpoisoned<'a, T>(
    cvar: &Condvar,
    guard: MutexGuard<'a, T>,
    dur: Duration,
) -> (MutexGuard<'a, T>, WaitTimeoutResult) {
    cvar.wait_timeout(guard, dur)
        .unwrap_or_else(|e| e.into_inner())
}

enum WaitForSpec {
    Port(u16),
    Regex(Arc<RegexMatcher>),
}

enum SessionLaunch {
    Direct(PathBuf, Vec<OsString>, HashMap<OsString, OsString>),
    CmdRaw(String),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum CloseReason {
    #[default]
    Open,
    /// Explicit `kill` (or manager drop): the remaining tail belongs to `kill`.
    Killed,
    /// Capacity reap of an already-exited session.
    Reaped,
}

impl CloseReason {
    fn is_closed(self) -> bool {
        self != Self::Open
    }

    /// Only an explicit kill aborts in-flight and queued output consumers. A capacity reap only
    /// removes an already-exited session from the table: consumers already holding its output
    /// state still drain the final buffered output and report `exited <code>`.
    fn aborts_consumers(self) -> bool {
        self == Self::Killed
    }

    fn error_message(self, id: &str) -> String {
        match self {
            Self::Reaped => format!("session '{id}' exited and was reaped (input not sent)"),
            Self::Killed | Self::Open => format!("session '{id}' was killed"),
        }
    }
}

#[derive(Default)]
struct SessionOutputState {
    buf: VecDeque<u8>,
    base_offset: u64,
    exited: bool,
    exit_code: Option<i32>,
    stdout_eof: bool,
    stderr_eof: bool,
    generation: u64,
    /// FIFO of output-consumer tickets; only the front ticket scans/drains `buf`.
    consumer_queue: VecDeque<u64>,
    next_consumer_id: u64,
    close_reason: CloseReason,
    #[cfg(test)]
    on_stdin_blocked: Option<std::sync::mpsc::Sender<()>>,
}

impl SessionOutputState {
    fn aborts_consumers(&self) -> bool {
        self.close_reason.aborts_consumers()
    }

    fn enqueue_consumer(&mut self) -> u64 {
        let ticket = self.next_consumer_id;
        self.next_consumer_id = self.next_consumer_id.wrapping_add(1);
        self.consumer_queue.push_back(ticket);
        ticket
    }

    fn remove_consumer(&mut self, ticket: u64) {
        if let Some(pos) = self.consumer_queue.iter().position(|&t| t == ticket) {
            self.consumer_queue.remove(pos);
        }
    }

    fn is_fully_finished(&self) -> bool {
        self.exited && self.stdout_eof && self.stderr_eof
    }

    fn end_offset(&self) -> u64 {
        self.base_offset.saturating_add(self.buf.len() as u64)
    }

    fn trim_front_utf8_continuations(&mut self) -> usize {
        let mut popped = 0usize;
        while popped < 3 {
            match self.buf.front() {
                Some(&b) if (b & 0b1100_0000) == 0b1000_0000 => {
                    self.buf.pop_front();
                    popped += 1;
                }
                _ => break,
            }
        }
        popped
    }

    fn push_bytes(&mut self, data: &[u8]) {
        self.push_bytes_with_cap(data, MAX_SESSION_BUF_BYTES);
    }

    fn push_bytes_with_cap(&mut self, data: &[u8], cap: usize) {
        if data.is_empty() || cap == 0 {
            return;
        }
        self.generation = self.generation.wrapping_add(1);
        if data.len() >= cap {
            let drop_old = self.buf.len();
            let skip_new = data.len() - cap;
            self.buf.clear();
            self.buf.extend(&data[skip_new..]);
            let extra = self.trim_front_utf8_continuations();
            self.base_offset = self
                .base_offset
                .saturating_add((drop_old + skip_new + extra) as u64);
            return;
        }
        let total = self.buf.len() + data.len();
        if total > cap {
            let drop_n = total - cap;
            self.buf.drain(..drop_n);
            self.buf.extend(data);
            let extra = self.trim_front_utf8_continuations();
            self.base_offset = self.base_offset.saturating_add((drop_n + extra) as u64);
        } else {
            self.buf.extend(data);
        }
    }

    /// Extracts raw bytes for an incremental window starting before `cursor`, aligned to a UTF-8
    /// char boundary.
    ///
    /// * `multiline == false` (pattern cannot match `\n`): re-includes up to
    ///   `REGEX_SCAN_OVERLAP_BYTES` and, when a newline exists in that overlap, starts right after
    ///   it (line start), since no match can span it.
    /// * `multiline == true`: re-includes up to `REGEX_SCAN_MULTILINE_OVERLAP_BYTES`, widened
    ///   backwards (by at most `REGEX_SCAN_OVERLAP_BYTES`) to the preceding line terminator, which
    ///   stays in the window (`\n`, or the whole `\r\n` pair) so patterns like `\r?\nPS ` still
    ///   match across a chunk boundary. `^` stays exact via the returned guard byte.
    ///
    /// Returns `(raw_bytes, window_start_offset, prev_byte_or_nl, end_offset, generation)`.
    fn snapshot_window_raw_from(
        &self,
        cursor: u64,
        multiline: bool,
    ) -> (Vec<u8>, u64, u8, u64, u64) {
        let end = self.end_offset();
        if self.buf.is_empty() || cursor >= end {
            return (Vec::new(), end, b'\n', end, self.generation);
        }
        let overlap = if multiline {
            REGEX_SCAN_MULTILINE_OVERLAP_BYTES
        } else {
            REGEX_SCAN_OVERLAP_BYTES
        };
        let raw_from = cursor
            .saturating_sub(overlap as u64)
            .max(self.base_offset);
        let mut start_idx = (raw_from - self.base_offset) as usize;
        let cursor_idx = (cursor.max(self.base_offset) - self.base_offset)
            .min(self.buf.len() as u64) as usize;

        // Skip up to 3 leading UTF-8 continuation bytes so we start on a char boundary.
        let mut skipped = 0usize;
        while start_idx < self.buf.len() && skipped < 3 {
            if (self.buf[start_idx] & 0b1100_0000) == 0b1000_0000 {
                start_idx += 1;
                skipped += 1;
            } else {
                break;
            }
        }

        if multiline {
            // Widen backwards (bounded) to the preceding `\n` so no ANSI CSI sequence is split
            // across the window start, then keep that terminator in the window. If none is near,
            // start mid-line; the guard byte below keeps `^` exact.
            if start_idx > 0 && self.buf[start_idx - 1] != b'\n' {
                let lo = start_idx.saturating_sub(REGEX_SCAN_OVERLAP_BYTES);
                match (lo..start_idx).rev().find(|&idx| self.buf[idx] == b'\n') {
                    Some(nl) => start_idx = nl,
                    // Buffer start is within reach: treat it as a line start, like the default path.
                    None if lo == 0 => start_idx = 0,
                    None => {}
                }
            }
            // Never split a `\r\n` pair at the window start (#96: `\r?\n` / `\r\n` patterns).
            if start_idx > 0
                && start_idx < self.buf.len()
                && self.buf[start_idx] == b'\n'
                && self.buf[start_idx - 1] == b'\r'
            {
                start_idx -= 1;
            }
        } else if start_idx > 0 && self.buf[start_idx - 1] != b'\n' {
            // Align to a newline inside [start_idx .. cursor_idx] so `^` anchors stay exact and no
            // ANSI CSI sequence is split across the window start.
            if let Some(rel_nl) = (start_idx..cursor_idx).position(|idx| self.buf[idx] == b'\n') {
                start_idx += rel_nl + 1;
            }
        }

        let at_line_start = start_idx == 0 || self.buf[start_idx - 1] == b'\n';
        let prev_byte = if !at_line_start {
            let b = self.buf[start_idx - 1];
            if b.is_ascii() && b != 0x1b { b } else { b'x' }
        } else {
            b'\n'
        };

        let mut bytes = Vec::with_capacity(self.buf.len() - start_idx);
        let (a, b) = self.buf.as_slices();
        if start_idx < a.len() {
            bytes.extend_from_slice(&a[start_idx..]);
            bytes.extend_from_slice(b);
        } else {
            bytes.extend_from_slice(&b[start_idx - a.len()..]);
        }
        let window_start_offset = self.base_offset.saturating_add(start_idx as u64);
        (bytes, window_start_offset, prev_byte, end, self.generation)
    }

    /// Decoded form of [`Self::snapshot_window_raw_from`].
    /// Returns `(text, prev_byte_or_nl, end_offset, generation)`.
    #[cfg(test)]
    fn snapshot_window_from(&self, cursor: u64, multiline: bool) -> (String, u8, u64, u64) {
        let (bytes, _, prev_byte, end, gen) = self.snapshot_window_raw_from(cursor, multiline);
        if bytes.is_empty() {
            return (String::new(), prev_byte, end, gen);
        }
        let pref = crate::encoding::fallback_preference_from_env_map(None);
        (
            crate::encoding::decode_vec_smart(bytes, pref, true).text,
            prev_byte,
            end,
            gen,
        )
    }

    #[cfg(test)]
    fn snapshot_string(&self) -> String {
        if self.buf.is_empty() {
            return String::new();
        }
        let mut bytes = Vec::with_capacity(self.buf.len());
        let (a, b) = self.buf.as_slices();
        bytes.extend_from_slice(a);
        bytes.extend_from_slice(b);
        let pref = crate::encoding::fallback_preference_from_env_map(None);
        crate::encoding::decode_vec_smart(bytes, pref, true).text
    }

    fn drain_string(&mut self) -> String {
        if self.buf.is_empty() {
            return String::new();
        }
        let len = self.buf.len();
        let bytes: Vec<u8> = self.buf.drain(..).collect();
        self.base_offset = self.base_offset.saturating_add(len as u64);
        let pref = crate::encoding::fallback_preference_from_env_map(None);
        crate::encoding::decode_vec_smart(bytes, pref, true).text
    }
}

struct Session {
    pid: u32,
    job: Arc<runner::JobHandle>,
    stdin_write: Arc<Mutex<Option<OwnedHandle>>>,
    shared: Arc<(Mutex<SessionOutputState>, Condvar)>,
    abort_flag: Arc<AtomicBool>,
    shutdown_event: Arc<OwnedHandle>,
    pump_thread: Option<JoinHandle<()>>,
}

type SessionSnapshotRow = (String, u32, Arc<(Mutex<SessionOutputState>, Condvar)>);

/// Manages long-running background sessions separately from one-shot `run` / `run_batch`.
pub struct SessionManager {
    sessions: Mutex<HashMap<String, Session>>,
    next_id: AtomicU64,
    max_sessions: usize,
    /// Bounded cache of compiled `wait_for` regexes (never `port:` specs).
    wait_for_cache: Mutex<HashMap<String, Arc<RegexMatcher>>>,
}

impl Default for SessionManager {
    fn default() -> Self {
        Self::new()
    }
}

/// RAII ownership of one output-consumer ticket; dropping it lets the next queued consumer run.
struct SessionConsumerGuard {
    shared: Arc<(Mutex<SessionOutputState>, Condvar)>,
    ticket: u64,
}

impl Drop for SessionConsumerGuard {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.shared;
        lock_unpoisoned(lock).remove_consumer(self.ticket);
        cvar.notify_all();
    }
}

enum ConsumerAcquire {
    Acquired(SessionConsumerGuard),
    TimedOut { exited: bool, exit_code: Option<i32> },
    Cancelled,
    Closing(CloseReason),
}

enum WaitOutcome {
    Done {
        text: String,
        exited: bool,
        exit_code: Option<i32>,
        matched: bool,
    },
    Cancelled,
    Closed(CloseReason),
}

/// Reserves the first ticket on a fresh session BEFORE it is published in `sessions`, so racing
/// `read`/`write` calls queue behind `start`'s initial wait instead of stealing its output.
fn reserve_initial_consumer_turn(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
) -> SessionConsumerGuard {
    let ticket = lock_unpoisoned(&shared.0).enqueue_consumer();
    SessionConsumerGuard {
        shared: shared.clone(),
        ticket,
    }
}

/// Waits (FIFO) for this caller's turn to consume session output. An idle session grants the
/// turn immediately even when `deadline` already passed (e.g. `wait_ms=0` polls).
fn acquire_consumer_turn(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    deadline: Instant,
    cancel: Option<&AtomicBool>,
) -> ConsumerAcquire {
    let (lock, cvar) = &**shared;
    let mut guard = lock_unpoisoned(lock);
    let ticket = guard.enqueue_consumer();
    loop {
        let give_up = if guard.aborts_consumers() {
            Some(ConsumerAcquire::Closing(guard.close_reason))
        } else if is_cancelled(cancel) {
            Some(ConsumerAcquire::Cancelled)
        } else if guard.consumer_queue.front() == Some(&ticket) {
            drop(guard);
            return ConsumerAcquire::Acquired(SessionConsumerGuard {
                shared: shared.clone(),
                ticket,
            });
        } else if Instant::now() >= deadline {
            Some(ConsumerAcquire::TimedOut {
                exited: guard.exited,
                exit_code: guard.exit_code,
            })
        } else {
            None
        };
        if let Some(outcome) = give_up {
            guard.remove_consumer(ticket);
            cvar.notify_all();
            return outcome;
        }
        let rem = deadline.saturating_duration_since(Instant::now());
        let step = if cancel.is_some() {
            rem.min(Duration::from_millis(25))
        } else {
            rem
        };
        let (ng, _) = wait_timeout_unpoisoned(cvar, guard, step);
        guard = ng;
    }
}

fn write_busy(id: &str, cap_ms: u64) -> String {
    format!(
        "session '{id}' busy: timed out after {cap_ms}ms waiting for another read/write (input not sent); retry later, or omit wait_for/wait_ms/timeout_ms to send without waiting for output"
    )
}

fn read_busy(id: &str, cap_ms: u64) -> String {
    format!(
        "session '{id}' busy: timed out after {cap_ms}ms waiting for another read/write to release its output (nothing consumed); retry later, or send input with a fire-and-forget write (no wait_for/wait_ms/timeout_ms) to unblock it"
    )
}

/// Writes `input` to the session's stdin and returns the output offset captured right before the
/// write (the `wait_for` stale-output boundary).
///
/// A fire-and-forget writer (no output ticket) can own stdin while its `WriteFile` blocks, so this
/// never blocks on that mutex: it polls on contention with neither the output nor the sessions lock
/// held. With `budget = Some((deadline, cap_ms))`, contention past `deadline` fails as busy without
/// sending; an uncontended stdin is always written, even at the deadline.
fn write_session_input(
    id: &str,
    input: &str,
    stdin: &Mutex<Option<OwnedHandle>>,
    shared: &(Mutex<SessionOutputState>, Condvar),
    budget: Option<(Instant, u64)>,
    cancel: Option<&AtomicBool>,
) -> Result<u64, String> {
    loop {
        let writer = match stdin.try_lock() {
            Ok(guard) => Some(guard),
            Err(TryLockError::Poisoned(err)) => Some(err.into_inner()),
            Err(TryLockError::WouldBlock) => None,
        };
        let state = lock_unpoisoned(&shared.0);
        if is_cancelled(cancel) {
            return Err("session request cancelled".to_string());
        }
        if state.close_reason.is_closed() {
            return Err(state.close_reason.error_message(id));
        }
        if let Some(writer) = writer {
            let handle = writer
                .as_ref()
                .ok_or_else(|| format!("session '{id}' stdin is closed"))?;
            let cursor = state.end_offset();
            drop(state);
            // Once WriteFile starts the input cannot be retracted.
            runner::write_all_handle(handle, input.as_bytes())?;
            return Ok(cursor);
        }
        let mut retry = Duration::from_millis(5);
        if let Some((deadline, cap_ms)) = budget {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(write_busy(id, cap_ms));
            }
            retry = retry.min(remaining);
        }
        #[cfg(test)]
        if let Some(tx) = &state.on_stdin_blocked {
            let _ = tx.send(());
        }
        drop(state);
        thread::sleep(retry);
    }
}

/// Marks the session closing BEFORE it is terminated, so queued and in-flight consumers react
/// (a kill aborts them and leaves the tail to `kill`; a reap lets them drain the final output).
fn mark_session_closing(shared: &(Mutex<SessionOutputState>, Condvar), reason: CloseReason) {
    let (lock, cvar) = shared;
    let mut guard = lock_unpoisoned(lock);
    if !guard.close_reason.is_closed() {
        guard.close_reason = reason;
    }
    cvar.notify_all();
}

fn shutdown_session(mut sess: Session, reason: CloseReason) {
    mark_session_closing(&sess.shared, reason);
    // Terminate job BEFORE taking stdin_write so any blocked WriteFile unblocks with ERROR_BROKEN_PIPE.
    runner::terminate_job(&sess.job, 1);
    sess.abort_flag.store(true, Ordering::Release);
    runner::signal_event(&sess.shutdown_event);
    drop(lock_unpoisoned(&sess.stdin_write).take());
    if let Some(handle) = sess.pump_thread.take() {
        let _ = handle.join();
    }
    drop(sess.job);
}

fn is_loopback_port_listening(port: u16, probe_timeout: Duration) -> bool {
    let addr_v4 = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
    let addr_v6 = SocketAddr::from((Ipv6Addr::LOCALHOST, port));
    TcpStream::connect_timeout(&addr_v4, probe_timeout).is_ok()
        || TcpStream::connect_timeout(&addr_v6, probe_timeout).is_ok()
}

impl SessionManager {
    pub fn new() -> Self {
        Self {
            sessions: Mutex::new(HashMap::new()),
            next_id: AtomicU64::new(1),
            max_sessions: MAX_SESSIONS,
            wait_for_cache: Mutex::new(HashMap::new()),
        }
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    #[cfg(test)]
    fn with_max_sessions(max_sessions: usize) -> Self {
        Self {
            sessions: Mutex::new(HashMap::new()),
            next_id: AtomicU64::new(1),
            max_sessions: max_sessions.max(1),
            wait_for_cache: Mutex::new(HashMap::new()),
        }
    }

    /// `parse_wait_for` with a bounded per-manager cache of compiled regexes, so REPL loops that
    /// repeat the same `wait_for` skip recompiling. `port:` specs and patterns over
    /// `WAIT_FOR_CACHE_MAX_PATTERN_BYTES` bypass the cache; invalid patterns are never cached.
    fn parse_wait_for_cached(&self, wait_for: &str) -> Result<WaitForSpec, String> {
        if wait_for.starts_with("port:") || wait_for.len() > WAIT_FOR_CACHE_MAX_PATTERN_BYTES {
            return parse_wait_for(wait_for);
        }
        if let Some(matcher) = lock_unpoisoned(&self.wait_for_cache).get(wait_for) {
            return Ok(WaitForSpec::Regex(Arc::clone(matcher)));
        }
        // Compile without holding the cache lock.
        let matcher = Arc::new(build_regex_matcher(wait_for)?);
        let mut cache = lock_unpoisoned(&self.wait_for_cache);
        if cache.len() >= WAIT_FOR_CACHE_MAX {
            cache.clear();
        }
        cache.insert(wait_for.to_string(), Arc::clone(&matcher));
        Ok(WaitForSpec::Regex(matcher))
    }

    fn reap_exited_locked(guard: &mut HashMap<String, Session>) -> Vec<Session> {
        let exited_ids: Vec<String> = guard
            .iter()
            .filter_map(|(id, sess)| {
                let (lock, _) = &*sess.shared;
                let st = lock_unpoisoned(lock);
                if st.exited {
                    Some(id.clone())
                } else {
                    None
                }
            })
            .collect();
        let mut reaped = Vec::with_capacity(exited_ids.len());
        for id in exited_ids {
            if let Some(sess) = guard.remove(&id) {
                reaped.push(sess);
            }
        }
        reaped
    }

    fn ensure_capacity_before_spawn(&self) -> Result<(), String> {
        let reaped = {
            let mut guard = lock_unpoisoned(&self.sessions);
            if guard.len() < self.max_sessions {
                return Ok(());
            }
            let reaped = Self::reap_exited_locked(&mut guard);
            if guard.len() >= self.max_sessions {
                drop(guard);
                for sess in reaped {
                    shutdown_session(sess, CloseReason::Reaped);
                }
                return Err(format!(
                    "maximum active sessions ({}) reached; kill or wait for an existing session first",
                    self.max_sessions
                ));
            }
            reaped
        };
        for sess in reaped {
            shutdown_session(sess, CloseReason::Reaped);
        }
        Ok(())
    }

    pub fn list(&self) -> Result<String, String> {
        let t0 = Instant::now();
        let snap: Vec<SessionSnapshotRow> = {
            let guard = lock_unpoisoned(&self.sessions);
            guard
                .iter()
                .map(|(id, s)| (id.clone(), s.pid, s.shared.clone()))
                .collect()
        };
        let mut rows: Vec<(u64, String, u32, bool, Option<i32>, usize)> =
            Vec::with_capacity(snap.len());
        for (id, pid, shared) in snap {
            let num = id.strip_prefix('s').and_then(|n| n.parse::<u64>().ok()).unwrap_or(u64::MAX);
            let (lock, _) = &*shared;
            let st = lock_unpoisoned(lock);
            rows.push((num, id, pid, st.exited, st.exit_code, st.buf.len()));
        }
        rows.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let ms = t0.elapsed().as_millis();
        if rows.is_empty() {
            return Ok(format!("no active sessions\n[{ms}ms · 0 sessions]"));
        }
        let mut out = String::new();
        for (_, id, pid, exited, exit_code, buf_len) in &rows {
            let status = if *exited {
                format!("exited {}", exit_code.unwrap_or(1))
            } else {
                "running".to_string()
            };
            out.push_str(&format!("{id} · pid {pid} · {status} · buffered {buf_len}B\n"));
        }
        let plural = if rows.len() == 1 { "" } else { "s" };
        out.push_str(&format!("[{ms}ms · {} session{plural}]", rows.len()));
        Ok(out)
    }

    #[cfg(test)]
    pub fn start_with_root_opts(
        &self,
        cmd: &str,
        cwd: Option<&str>,
        root: Option<&Path>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
    ) -> Result<String, String> {
        self.start_with_root_opts_cancel(cmd, cwd, root, wait_for, timeout_ms, None)
    }

    #[cfg(test)]
    pub fn start_with_root_opts_cancel(
        &self,
        cmd: &str,
        cwd: Option<&str>,
        root: Option<&Path>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
    ) -> Result<String, String> {
        self.start_with_root_opts_cancel_cap(cmd, cwd, root, wait_for, timeout_ms, cancel, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn start_with_root_opts_cancel_cap(
        &self,
        cmd: &str,
        cwd: Option<&str>,
        root: Option<&Path>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
        max_output_bytes: Option<usize>,
    ) -> Result<String, String> {
        if is_cancelled(cancel) {
            return Err("session request cancelled".to_string());
        }
        let t0 = Instant::now();
        let resolved_cwd = match (root, cwd) {
            (Some(r), None) => shell::canonicalize_clean(r).unwrap_or_else(|_| r.to_path_buf()),
            (Some(r), Some(raw)) if raw.trim().is_empty() => {
                shell::canonicalize_clean(r).unwrap_or_else(|_| r.to_path_buf())
            }
            (Some(r), Some(raw)) => {
                let p = shell::normalize_windows_path(raw.trim());
                let candidate = if p.is_absolute() { p } else { r.join(p) };
                shell::check_path_within_root(r, &candidate)?
            }
            (None, _) => shell::resolve_cwd(cwd).map_err(|e| e.to_string())?,
        };
        if !resolved_cwd.is_dir() {
            return Err(format!(
                "session cwd is not an existing directory: {}",
                resolved_cwd.display()
            ));
        }

        // Validate wait_for BEFORE spawning so an invalid regex or port:0 never leaks a child.
        let wait_spec = match wait_for {
            Some(pattern) => Some(self.parse_wait_for_cached(pattern)?),
            None => None,
        };

        if let Some(WaitForSpec::Port(port)) = wait_spec.as_ref() {
            if is_loopback_port_listening(*port, Duration::from_millis(12)) {
                return Err(format!(
                    "port {port} already has an active listener before session start"
                ));
            }
        }

        self.ensure_capacity_before_spawn()?;

        let env = runner::cached_process_env();
        let launch = resolve_session_command(cmd, &resolved_cwd, &env)?;

        let mut child = match launch {
            SessionLaunch::Direct(program, args, launch_env) => {
                ManagedChild::spawn(&program, &args, &resolved_cwd, &launch_env)?
            }
            SessionLaunch::CmdRaw(raw_cmd) => {
                ManagedChild::spawn_cmd_raw(&raw_cmd, &resolved_cwd, &env)?
            }
        };
        let pid = child.pid();
        let job = child.job().clone();
        let stdin_h = child.take_stdin_write().expect("stdin_write");
        let abort_flag = Arc::new(AtomicBool::new(false));
        let shutdown_event = Arc::new(runner::create_manual_reset_event()?);

        let shared = Arc::new((
            Mutex::new(SessionOutputState {
                buf: VecDeque::with_capacity(4096),
                ..Default::default()
            }),
            Condvar::new(),
        ));

        let shared_pump = shared.clone();
        let abort_pump = abort_flag.clone();
        let event_pump = shutdown_event.clone();
        let pump_thread = thread::spawn(move || {
            let mut stdout_sink = PipeSink::stream({
                let sh = shared_pump.clone();
                move |chunk: &[u8]| {
                    let (lock, cvar) = &*sh;
                    let mut guard = lock_unpoisoned(lock);
                    guard.push_bytes(chunk);
                    cvar.notify_all();
                }
            });
            let mut stderr_sink = PipeSink::stream({
                let sh = shared_pump.clone();
                move |chunk: &[u8]| {
                    let (lock, cvar) = &*sh;
                    let mut guard = lock_unpoisoned(lock);
                    guard.push_bytes(chunk);
                    cvar.notify_all();
                }
            });
            let mut on_exit = {
                let sh = shared_pump.clone();
                move |code: i32| {
                    let (lock, cvar) = &*sh;
                    let mut guard = lock_unpoisoned(lock);
                    guard.exited = true;
                    guard.exit_code = Some(code);
                    guard.generation = guard.generation.wrapping_add(1);
                    cvar.notify_all();
                }
            };
            let mut on_stdout_eof = {
                let sh = shared_pump.clone();
                move || {
                    let (lock, cvar) = &*sh;
                    let mut guard = lock_unpoisoned(lock);
                    guard.stdout_eof = true;
                    guard.generation = guard.generation.wrapping_add(1);
                    cvar.notify_all();
                }
            };
            let mut on_stderr_eof = {
                let sh = shared_pump.clone();
                move || {
                    let (lock, cvar) = &*sh;
                    let mut guard = lock_unpoisoned(lock);
                    guard.stderr_eof = true;
                    guard.generation = guard.generation.wrapping_add(1);
                    cvar.notify_all();
                }
            };

            let outcome = child.drive(
                ChildMode::Session,
                &mut stdout_sink,
                &mut stderr_sink,
                None,
                (&abort_pump, Some(&event_pump)),
                ChildHooks {
                    on_primary_exit: Some(&mut on_exit),
                    on_stdout_eof: Some(&mut on_stdout_eof),
                    on_stderr_eof: Some(&mut on_stderr_eof),
                },
            );
            drop(child);

            let (lock, cvar) = &*shared_pump;
            let mut guard = lock_unpoisoned(lock);
            if !guard.exited {
                guard.exited = true;
                guard.exit_code = Some(outcome.exit_code);
            }
            guard.stdout_eof = true;
            guard.stderr_eof = true;
            guard.generation = guard.generation.wrapping_add(1);
            cvar.notify_all();
        });

        let id = format!("s{}", self.next_id.fetch_add(1, Ordering::Relaxed));
        let session = Session {
            pid,
            job,
            stdin_write: Arc::new(Mutex::new(Some(stdin_h))),
            shared: shared.clone(),
            abort_flag,
            shutdown_event,
            pump_thread: Some(pump_thread),
        };

        // Reserve the initial consumer turn BEFORE exposing the session in `self.sessions` so
        // concurrent `read`/`write` calls queue behind `start`'s initial wait.
        let initial_consumer = reserve_initial_consumer_turn(&shared);

        // Register session BEFORE `wait_for` so concurrent list/drop/capacity checks see it.
        let mut reaped_for_cap = Vec::new();
        let rejected_session: Option<Session> = {
            let mut guard = lock_unpoisoned(&self.sessions);
            if guard.len() >= self.max_sessions {
                reaped_for_cap = Self::reap_exited_locked(&mut guard);
            }
            if guard.len() >= self.max_sessions {
                Some(session)
            } else {
                guard.insert(id.clone(), session);
                None
            }
        };
        for old_sess in reaped_for_cap {
            shutdown_session(old_sess, CloseReason::Reaped);
        }
        if let Some(rejected) = rejected_session {
            drop(initial_consumer);
            shutdown_session(rejected, CloseReason::Killed);
            return Err(format!(
                "maximum active sessions ({}) reached; kill or wait for an existing session first",
                self.max_sessions
            ));
        }

        // The initial wait budget starts AFTER registration so spawn/validation/probe latency
        // never eats into `timeout_ms` (`t0` still drives the total elapsed footer).
        let wait_t0 = Instant::now();
        let wait_outcome = {
            let _consumer = initial_consumer;
            if let Some(spec) = wait_spec.as_ref() {
                let cap_ms = timeout_ms.unwrap_or(10_000).clamp(50, 30_000);
                let deadline = wait_t0 + Duration::from_millis(cap_ms);
                wait_for_session_condition_deadline(&shared, spec, deadline, None, cancel)
            } else {
                let cap_ms = timeout_ms.unwrap_or(50).min(5_000);
                let deadline = wait_t0 + Duration::from_millis(cap_ms);
                wait_until_output_or_exit_deadline(&shared, deadline, cap_ms > 0, cancel)
            }
        };
        let (initial_output, exited, exit_code, matched) = match wait_outcome {
            WaitOutcome::Done {
                text,
                exited,
                exit_code,
                matched,
            } if !is_cancelled(cancel) => (text, exited, exit_code, matched),
            WaitOutcome::Closed(reason) => return Err(reason.error_message(&id)),
            WaitOutcome::Done { .. } | WaitOutcome::Cancelled => {
                let _ = self.kill(&id);
                return Err("session request cancelled".to_string());
            }
        };

        let ms = t0.elapsed().as_millis();
        let status = format_session_status(
            &id,
            Some(pid),
            exited,
            exit_code,
            wait_for.is_some() && !matched,
        );
        let header = format!("session {id} started (pid {pid})\n");
        let footer = format!("[{ms}ms · session {id} · {status}]");
        let clean = cap_session_body(
            initial_output,
            max_output_bytes,
            header.len() + footer.len() + 2,
        );
        let mut out = header;
        if !clean.is_empty() {
            out.push_str(&clean);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&footer);
        Ok(out)
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    #[cfg(test)]
    pub fn read_opts(
        &self,
        id: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
    ) -> Result<String, String> {
        self.read_opts_cancel(id, wait_ms, wait_for, timeout_ms, None)
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    #[cfg(test)]
    pub fn read_opts_cancel(
        &self,
        id: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
    ) -> Result<String, String> {
        self.read_opts_cancel_cap(id, wait_ms, wait_for, timeout_ms, cancel, None)
    }

    pub fn read_opts_cancel_cap(
        &self,
        id: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
        max_output_bytes: Option<usize>,
    ) -> Result<String, String> {
        let t0 = Instant::now();
        let wait_spec = match wait_for {
            Some(pattern) => Some(self.parse_wait_for_cached(pattern)?),
            None => None,
        };
        let shared = {
            let guard = lock_unpoisoned(&self.sessions);
            let sess = guard
                .get(id)
                .ok_or_else(|| format!("unknown session '{id}'"))?;
            sess.shared.clone()
        };

        let cap_ms = if wait_spec.is_some() {
            timeout_ms.or(wait_ms).unwrap_or(10_000).clamp(50, 30_000)
        } else {
            wait_ms.or(timeout_ms).unwrap_or(0).min(10_000)
        };
        let admission_deadline = t0 + Duration::from_millis(cap_ms);
        let consumer = match acquire_consumer_turn(&shared, admission_deadline, cancel) {
            ConsumerAcquire::Acquired(guard) => guard,
            ConsumerAcquire::Cancelled => return Err("session request cancelled".to_string()),
            ConsumerAcquire::Closing(reason) => return Err(reason.error_message(id)),
            // Never report a queue timeout as "wait_for timed out": nothing was scanned.
            ConsumerAcquire::TimedOut { .. } if wait_spec.is_some() => {
                return Err(read_busy(id, cap_ms));
            }
            ConsumerAcquire::TimedOut { exited, exit_code } => {
                // Plain poll while another consumer owns the output: consume nothing, say why.
                let ms = t0.elapsed().as_millis();
                let status = format_session_status(id, None, exited, exit_code, false);
                return Ok(format!(
                    "[{ms}ms · session {id} · {status} · busy — another read/write is consuming output; retry]"
                ));
            }
        };
        // Admission and output wait have separate budgets: time spent queued behind another
        // consumer never eats this read's own wait.
        let wait_deadline = Instant::now() + Duration::from_millis(cap_ms);
        let outcome = if let Some(spec) = wait_spec.as_ref() {
            wait_for_session_condition_deadline(&shared, spec, wait_deadline, None, cancel)
        } else {
            wait_until_output_or_exit_deadline(&shared, wait_deadline, cap_ms > 0, cancel)
        };
        drop(consumer);
        let (text, exited, exit_code, matched) = match outcome {
            WaitOutcome::Done {
                text,
                exited,
                exit_code,
                matched,
            } if !is_cancelled(cancel) => (text, exited, exit_code, matched),
            WaitOutcome::Closed(reason) => return Err(reason.error_message(id)),
            WaitOutcome::Done { .. } | WaitOutcome::Cancelled => {
                return Err("session request cancelled".to_string());
            }
        };

        let ms = t0.elapsed().as_millis();
        let status = format_session_status(
            id,
            None,
            exited,
            exit_code,
            wait_for.is_some() && !matched,
        );
        let footer = format!("[{ms}ms · session {id} · {status}]");
        let clean = cap_session_body(text, max_output_bytes, footer.len() + 2);
        let mut out = String::new();
        if !clean.is_empty() {
            out.push_str(&clean);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&footer);
        Ok(out)
    }

    #[cfg(test)]
    pub fn write(&self, id: &str, input: &str) -> Result<String, String> {
        self.write_opts_cancel(id, input, None, None, None, None)
    }

    #[cfg(test)]
    pub fn write_opts(
        &self,
        id: &str,
        input: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
    ) -> Result<String, String> {
        self.write_opts_cancel(id, input, wait_ms, wait_for, timeout_ms, None)
    }

    #[cfg(test)]
    pub fn write_opts_cancel(
        &self,
        id: &str,
        input: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
    ) -> Result<String, String> {
        self.write_opts_cancel_cap(id, input, wait_ms, wait_for, timeout_ms, cancel, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn write_opts_cancel_cap(
        &self,
        id: &str,
        input: &str,
        wait_ms: Option<u64>,
        wait_for: Option<&str>,
        timeout_ms: Option<u64>,
        cancel: Option<&AtomicBool>,
        max_output_bytes: Option<usize>,
    ) -> Result<String, String> {
        let t0 = Instant::now();
        let wait_spec = match wait_for {
            Some(pattern) => Some(self.parse_wait_for_cached(pattern)?),
            None => None,
        };
        let (stdin_arc, shared) = {
            let guard = lock_unpoisoned(&self.sessions);
            let sess = guard
                .get(id)
                .ok_or_else(|| format!("unknown session '{id}'"))?;
            (sess.stdin_write.clone(), sess.shared.clone())
        };

        // Fire-and-forget write (no wait_for/wait_ms/timeout_ms): bypass the output consumer
        // queue so a caller can send stdin to wake a concurrently blocked `read(wait_for)`.
        if wait_for.is_none() && wait_ms.is_none() && timeout_ms.is_none() {
            write_session_input(id, input, &stdin_arc, &shared, None, cancel)?;
            let ms = t0.elapsed().as_millis();
            return Ok(format!(
                "wrote {} bytes to session {id}\n[{ms}ms · session {id} · wrote {} bytes]",
                input.len(),
                input.len()
            ));
        }

        let cap_ms = if wait_spec.is_some() {
            timeout_ms.or(wait_ms).unwrap_or(10_000).clamp(50, 30_000)
        } else {
            wait_ms.or(timeout_ms).unwrap_or(200).min(10_000)
        };
        // Admission (queue turn + stdin contention) is bounded by `t0 + cap_ms`; failing it
        // returns busy WITHOUT sending input.
        let admission_deadline = t0 + Duration::from_millis(cap_ms);
        let _consumer = match acquire_consumer_turn(&shared, admission_deadline, cancel) {
            ConsumerAcquire::Acquired(guard) => guard,
            ConsumerAcquire::Cancelled => return Err("session request cancelled".to_string()),
            ConsumerAcquire::Closing(reason) => return Err(reason.error_message(id)),
            ConsumerAcquire::TimedOut { .. } => return Err(write_busy(id, cap_ms)),
        };
        let start_cursor = write_session_input(
            id,
            input,
            &stdin_arc,
            &shared,
            Some((admission_deadline, cap_ms)),
            cancel,
        )?;

        // The output wait gets its full budget from the moment the input was actually sent, so
        // time spent queued never leaves a just-sent command with ~0ms to answer.
        let wait_deadline = Instant::now() + Duration::from_millis(cap_ms);
        let outcome = if let Some(spec) = wait_spec.as_ref() {
            wait_for_session_condition_deadline(
                &shared,
                spec,
                wait_deadline,
                Some(start_cursor),
                cancel,
            )
        } else {
            wait_until_output_or_exit_deadline(&shared, wait_deadline, cap_ms > 0, cancel)
        };
        let (text, exited, exit_code, matched) = match outcome {
            WaitOutcome::Done {
                text,
                exited,
                exit_code,
                matched,
            } if !is_cancelled(cancel) => (text, exited, exit_code, matched),
            WaitOutcome::Closed(reason) => return Err(reason.error_message(id)),
            WaitOutcome::Done { .. } | WaitOutcome::Cancelled => {
                return Err("session request cancelled".to_string());
            }
        };

        let ms = t0.elapsed().as_millis();
        let status = format_session_status(
            id,
            None,
            exited,
            exit_code,
            wait_for.is_some() && !matched,
        );
        let footer = format!("[{ms}ms · session {id} · {status}]");
        let clean = cap_session_body(text, max_output_bytes, footer.len() + 2);
        let mut out = String::new();
        if !clean.is_empty() {
            out.push_str(&clean);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&footer);
        Ok(out)
    }

    pub fn kill(&self, id: &str) -> Result<String, String> {
        self.kill_cap(id, None)
    }

    pub fn kill_cap(&self, id: &str, max_output_bytes: Option<usize>) -> Result<String, String> {
        let t0 = Instant::now();
        let sess = {
            let mut guard = lock_unpoisoned(&self.sessions);
            guard
                .remove(id)
                .ok_or_else(|| format!("unknown session '{id}'"))?
        };

        let pid = sess.pid;
        let shared = sess.shared.clone();
        shutdown_session(sess, CloseReason::Killed);

        let tail = {
            let (lock, _) = &*shared;
            let mut guard = lock_unpoisoned(lock);
            guard.drain_string()
        };
        let ms = t0.elapsed().as_millis();
        let footer = format!("session {id} (pid {pid}) killed\n[{ms}ms · session {id} killed]");
        let clean_tail = cap_session_body(tail, max_output_bytes, footer.len() + 2);

        let mut out = String::new();
        if !clean_tail.is_empty() {
            out.push_str(&clean_tail);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&footer);
        Ok(out)
    }
}

fn cap_session_body(text: String, max_output_bytes: Option<usize>, overhead: usize) -> String {
    let max_bytes = max_output_bytes
        .unwrap_or_else(|| output::configured_max_output_bytes(output::DEFAULT_RUN_MAX_OUTPUT_BYTES));
    if max_bytes == 0 {
        return text;
    }
    let body_budget = max_bytes.saturating_sub(overhead);
    if body_budget == 0 {
        return String::new();
    }
    output::cap_mcp_output(text, body_budget)
}

fn format_session_status(
    id: &str,
    pid: Option<u32>,
    exited: bool,
    exit_code: Option<i32>,
    wait_for_timed_out: bool,
) -> String {
    match (exited, exit_code, wait_for_timed_out, pid) {
        (true, code, _, _) => format!("exited {}", code.unwrap_or(1)),
        (false, _, true, Some(p)) => format!(
            "pid {p} · wait_for timed out — session still running; call session(action=\"kill\", id=\"{id}\") to stop"
        ),
        (false, _, true, None) => format!(
            "running · wait_for timed out — session still running; call session(action=\"kill\", id=\"{id}\") to stop"
        ),
        (false, _, false, Some(p)) => format!("pid {p}"),
        (false, _, false, None) => "running".to_string(),
    }
}

fn parse_wait_for(wait_for: &str) -> Result<WaitForSpec, String> {
    if let Some(port_str) = wait_for.strip_prefix("port:") {
        let port: u16 = port_str
            .trim()
            .parse()
            .map_err(|_| format!("invalid port in wait_for '{wait_for}'"))?;
        if port == 0 {
            return Err("invalid port 0 in wait_for".to_string());
        }
        return Ok(WaitForSpec::Port(port));
    }
    Ok(WaitForSpec::Regex(Arc::new(build_regex_matcher(wait_for)?)))
}

fn build_regex_matcher(wait_for: &str) -> Result<RegexMatcher, String> {
    RegexMatcherBuilder::new()
        .multi_line(true)
        .crlf(true)
        // `crlf(true)` also sets `line_terminator = Some(CRLF)`, which forbids literal `\r`/`\n`
        // in patterns (only needed by line-oriented `grep_searcher`). Clearing `line_terminator`
        // AFTER `crlf(true)` keeps CRLF-aware `^`/`$` anchors while allowing `\r?\n`, `\r\n`,
        // `\n`, and multi-line `wait_for` regexes on raw session output (#96).
        .line_terminator(None)
        .size_limit(2 * 1024 * 1024)
        .dfa_size_limit(2 * 1024 * 1024)
        .build(wait_for)
        .map_err(|e| format!("invalid wait_for regex '{wait_for}': {e}"))
}

/// Whether a compiled `wait_for` regex may consume `\n` (and so needs the wider multi-line scan
/// window). Conservative: CRLF `^`/`$` anchors also count, since grep-regex marks `\r`/`\n` as
/// possibly matching for them.
fn regex_can_match_newline(matcher: &RegexMatcher) -> bool {
    matcher
        .non_matching_bytes()
        .is_none_or(|set| !set.contains(b'\n'))
}

fn is_cancelled(cancel: Option<&AtomicBool>) -> bool {
    cancel.is_some_and(|c| c.load(Ordering::Relaxed))
}

fn drain_eof_grace<'a>(
    mut guard: std::sync::MutexGuard<'a, SessionOutputState>,
    cvar: &Condvar,
    cancel: Option<&AtomicBool>,
) -> std::sync::MutexGuard<'a, SessionOutputState> {
    if guard.exited
        && !(guard.stdout_eof && guard.stderr_eof)
        && !guard.aborts_consumers()
        && !is_cancelled(cancel)
    {
        let drain_dl = Instant::now() + Duration::from_millis(EOF_DRAIN_GRACE_MS);
        while !(guard.stdout_eof && guard.stderr_eof)
            && !guard.aborts_consumers()
            && !is_cancelled(cancel)
        {
            let now = Instant::now();
            if now >= drain_dl {
                break;
            }
            let (ng, wr) = wait_timeout_unpoisoned(cvar, guard, drain_dl.duration_since(now));
            guard = ng;
            if wr.timed_out() {
                break;
            }
        }
    }
    guard
}

/// Final drain shared by every wait path: a kill or cancel leaves the buffer untouched (the
/// tail belongs to `kill` / the next consumer); otherwise drains it as this consumer's output.
fn finish_wait(
    mut guard: MutexGuard<'_, SessionOutputState>,
    cancel: Option<&AtomicBool>,
    matched: bool,
) -> WaitOutcome {
    if guard.aborts_consumers() {
        return WaitOutcome::Closed(guard.close_reason);
    }
    if is_cancelled(cancel) {
        return WaitOutcome::Cancelled;
    }
    WaitOutcome::Done {
        text: guard.drain_string(),
        exited: guard.exited,
        exit_code: guard.exit_code,
        matched,
    }
}

fn wait_until_output_or_exit_deadline(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    deadline: Instant,
    allow_wait: bool,
    cancel: Option<&AtomicBool>,
) -> WaitOutcome {
    let (lock, cvar) = &**shared;
    let mut guard = lock_unpoisoned(lock);
    if allow_wait {
        while guard.buf.is_empty()
            && !guard.is_fully_finished()
            && !guard.aborts_consumers()
            && !is_cancelled(cancel)
        {
            let now = Instant::now();
            if now >= deadline {
                break;
            }
            let step = if cancel.is_some() {
                deadline.duration_since(now).min(Duration::from_millis(25))
            } else {
                deadline.duration_since(now)
            };
            let (ng, _) = wait_timeout_unpoisoned(cvar, guard, step);
            guard = ng;
        }
    }
    let guard = drain_eof_grace(guard, cvar, cancel);
    finish_wait(guard, cancel, true)
}

fn next_utf8_char_boundary(bytes: &[u8], pos: usize) -> usize {
    if pos >= bytes.len() {
        return bytes.len();
    }
    let mut next = pos + 1;
    while next < bytes.len() && (bytes[next] & 0b1100_0000) == 0b1000_0000 {
        next += 1;
    }
    next
}

fn decode_window_with_boundary(
    raw: Vec<u8>,
    raw_split: Option<usize>,
    pref: crate::encoding::FallbackPreference,
) -> (String, Option<usize>) {
    use crate::encoding::{self, FallbackPreference, SourceEncoding};
    let Some(split) = raw_split else {
        return (encoding::decode_vec_smart(raw, pref, true).text, None);
    };
    let split = split.min(raw.len());
    let utf8 = |text: String| {
        // A scalar completed after the write belongs to the new side.
        let mut boundary = split.min(text.len());
        while !text.is_char_boundary(boundary) {
            boundary -= 1;
        }
        (text, Some(boundary))
    };
    let explicit_utf16 =
        matches!(pref, FallbackPreference::Explicit(enc) if encoding::is_utf16_encoding(enc));
    let raw = if explicit_utf16 {
        raw
    } else {
        match String::from_utf8(raw) {
            Ok(text) => return utf8(text),
            Err(err) => {
                let invalid = err.utf8_error();
                let mut bytes = err.into_bytes();
                if invalid.error_len().is_none() {
                    // The last 1–3 bytes may already be a complete, unterminated
                    // code-page prompt. Only interpret that suffix as fallback;
                    // the next snapshot can still complete the UTF-8 scalar.
                    let end = invalid.valid_up_to();
                    let suffix = bytes.split_off(end);
                    let (mut text, mut boundary) =
                        utf8(String::from_utf8(bytes).expect("validated UTF-8 prefix"));
                    let (tail, source) =
                        encoding::decode_bytes_smart_with_encoding(&suffix, pref, true);
                    if let (SourceEncoding::Codepage(enc), 0) = (source, tail.invalid_sequences) {
                        if split > end {
                            let prefix = &suffix[..split - end];
                            boundary = Some(end + decoded_prefix_len(enc, prefix));
                        }
                        text.push_str(&tail.text);
                    }
                    return (text, boundary);
                }
                bytes
            }
        }
    };

    // Detect only on the full window. Replay the prefix with that exact encoding
    // and last=false, so a partial code unit at the write is not flushed as U+FFFD.
    let (full, source) = encoding::decode_bytes_smart_with_encoding(&raw, pref, true);
    let (enc, skip) = match source {
        SourceEncoding::Utf8 => (encoding_rs::UTF_8, 0),
        SourceEncoding::Codepage(enc) => (enc, 0),
        SourceEncoding::Utf16Le { bom } => (encoding_rs::UTF_16LE, usize::from(bom) * 2),
        SourceEncoding::Utf16Be { bom } => (encoding_rs::UTF_16BE, usize::from(bom) * 2),
    };
    let prefix = &raw[skip.min(split)..split];
    (full.text, Some(decoded_prefix_len(enc, prefix)))
}

fn decoded_prefix_len(enc: &'static encoding_rs::Encoding, prefix: &[u8]) -> usize {
    let mut decoder = enc.new_decoder_without_bom_handling();
    let capacity = decoder
        .max_utf8_buffer_length(prefix.len())
        .expect("bounded session snapshot");
    let mut decoded = String::with_capacity(capacity);
    let (_, read, _) = decoder.decode_to_string(prefix, &mut decoded, false);
    debug_assert_eq!(read, prefix.len());
    decoded.len()
}

#[cfg(test)]
fn regex_matches_with_min_pos_counted(
    matcher: &RegexMatcher,
    haystack: &[u8],
    search_from: usize,
    min_new_pos: Option<usize>,
    find_at_calls: &mut usize,
) -> bool {
    regex_matches_with_min_pos(matcher, haystack, search_from, min_new_pos, || {
        *find_at_calls += 1;
        true
    })
}

fn regex_matches_with_min_pos(
    matcher: &RegexMatcher,
    haystack: &[u8],
    search_from: usize,
    min_new_pos: Option<usize>,
    mut can_probe: impl FnMut() -> bool,
) -> bool {
    let Some(min_pos) = min_new_pos else {
        return if search_from == 0 {
            matcher.is_match(haystack).unwrap_or(false)
        } else {
            can_probe() && matcher.find_at(haystack, search_from).ok().flatten().is_some()
        };
    };
    // First probe from `search_from` (1 call) so a cross-write match whose first occurrence spans
    // >2 KiB (e.g. #96 multi-line `(?s)BEGIN.*END` across chunks) still succeeds in O(1). If an
    // earlier match lies strictly pre-write, jump retries to at most `REGEX_SCAN_OVERLAP_BYTES`
    // (2 KiB) before `min_pos` so total `find_at` calls stay strictly `<= REGEX_SCAN_OVERLAP_BYTES + 2`
    // even on 16 KiB multi-line windows (`find_at` still consults bytes before `pos` for `^`/`\b`).
    let mut window_floor = search_from.max(min_pos.saturating_sub(REGEX_SCAN_OVERLAP_BYTES));
    while window_floor > search_from
        && window_floor < haystack.len()
        && (haystack[window_floor] & 0b1100_0000) == 0b1000_0000
    {
        window_floor -= 1;
    }
    let mut pos = search_from;
    while pos <= haystack.len() && can_probe() {
        let Ok(Some(m)) = matcher.find_at(haystack, pos) else {
            return false;
        };
        let covers_new = if m.start() == m.end() {
            m.start() >= min_pos
        } else {
            m.end() > min_pos
        };
        if covers_new {
            return true;
        }
        if m.start() >= haystack.len() {
            return false;
        }
        // Advance strictly past `m.start()` by one UTF-8 scalar so overlapping matches
        // that extend into post-write output (e.g. `aba` across `aba` + `ba`) are not skipped,
        // jumping to `window_floor` once a pre-write match earlier than 2 KiB is rejected.
        let next_pos = next_utf8_char_boundary(haystack, m.start()).max(window_floor);
        if next_pos <= pos {
            return false;
        }
        pos = next_pos;
    }
    false
}

/// Test shim: tuple form of [`wait_for_session_condition_deadline`] with a relative budget
/// (a cancel/kill outcome reports `matched = false` with nothing drained).
#[cfg(test)]
fn wait_for_session_condition(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    spec: &WaitForSpec,
    cap_ms: u64,
    start_cursor: Option<u64>,
    cancel: Option<&AtomicBool>,
) -> (String, bool, Option<i32>, bool) {
    let deadline = Instant::now() + Duration::from_millis(cap_ms);
    let outcome =
        wait_for_session_condition_inner(shared, spec, deadline, start_cursor, cancel, None);
    wait_outcome_tuple(shared, outcome)
}

#[cfg(test)]
fn wait_outcome_tuple(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    outcome: WaitOutcome,
) -> (String, bool, Option<i32>, bool) {
    match outcome {
        WaitOutcome::Done {
            text,
            exited,
            exit_code,
            matched,
        } => (text, exited, exit_code, matched),
        WaitOutcome::Cancelled | WaitOutcome::Closed(_) => {
            let guard = lock_unpoisoned(&shared.0);
            (String::new(), guard.exited, guard.exit_code, false)
        }
    }
}

fn wait_for_session_condition_deadline(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    spec: &WaitForSpec,
    deadline: Instant,
    start_cursor: Option<u64>,
    cancel: Option<&AtomicBool>,
) -> WaitOutcome {
    wait_for_session_condition_inner(shared, spec, deadline, start_cursor, cancel, None)
}

/// Waits for `spec` on session output. The caller must own the session's consumer turn.
/// Returns `Closed(Killed)` / `Cancelled` WITHOUT draining, so a kill's tail is reported exactly
/// once (by `kill`) and a cancelled consumer leaves unconsumed output for the next one.
fn wait_for_session_condition_inner(
    shared: &Arc<(Mutex<SessionOutputState>, Condvar)>,
    spec: &WaitForSpec,
    deadline: Instant,
    start_cursor: Option<u64>,
    cancel: Option<&AtomicBool>,
    after_snapshot_hook: Option<&dyn Fn()>,
) -> WaitOutcome {
    let (lock, cvar) = &**shared;

    match spec {
        WaitForSpec::Port(port) => {
            let addr_v4 = SocketAddr::from((Ipv4Addr::LOCALHOST, *port));
            let addr_v6 = SocketAddr::from((Ipv6Addr::LOCALHOST, *port));
            let mut connected = false;
            loop {
                if is_cancelled(cancel) {
                    break;
                }
                // Check exited/killed state BEFORE probing loopback so a process that died on
                // EADDRINUSE cannot match a pre-existing or external listener.
                {
                    let guard = lock_unpoisoned(lock);
                    if guard.exited || guard.aborts_consumers() {
                        break;
                    }
                }
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    break;
                }
                let probe_timeout = rem.min(Duration::from_millis(10)).max(Duration::from_millis(1));
                let v4_ok = TcpStream::connect_timeout(&addr_v4, probe_timeout).is_ok();
                let v6_ok = if !v4_ok && !is_cancelled(cancel) {
                    let rem_v6 = deadline.saturating_duration_since(Instant::now());
                    let stop = {
                        let g = lock_unpoisoned(lock);
                        g.exited || g.aborts_consumers()
                    };
                    if stop || rem_v6.is_zero() {
                        false
                    } else {
                        let t6 = rem_v6.min(Duration::from_millis(10)).max(Duration::from_millis(1));
                        TcpStream::connect_timeout(&addr_v6, t6).is_ok()
                    }
                } else {
                    false
                };
                if v4_ok || v6_ok {
                    let guard = lock_unpoisoned(lock);
                    if !guard.exited && !guard.aborts_consumers() {
                        connected = true;
                    }
                    break;
                }
                let now = Instant::now();
                if now >= deadline || is_cancelled(cancel) {
                    break;
                }
                let next_probe = (now + Duration::from_millis(25)).min(deadline);
                let mut guard = lock_unpoisoned(lock);
                while !guard.exited && !guard.aborts_consumers() && !is_cancelled(cancel) {
                    let cur = Instant::now();
                    if cur >= next_probe {
                        break;
                    }
                    let (ng, wr) =
                        wait_timeout_unpoisoned(cvar, guard, next_probe.duration_since(cur));
                    guard = ng;
                    if wr.timed_out() {
                        break;
                    }
                }
                if guard.exited
                    || guard.aborts_consumers()
                    || is_cancelled(cancel)
                    || Instant::now() >= deadline
                {
                    break;
                }
            }
            let guard = drain_eof_grace(lock_unpoisoned(lock), cvar, cancel);
            finish_wait(guard, cancel, connected)
        }
        WaitForSpec::Regex(matcher) => {
            let multiline = regex_can_match_newline(matcher);
            let matched;
            let mut guard = lock_unpoisoned(lock);
            let mut scan_cursor = start_cursor
                .unwrap_or(guard.base_offset)
                .max(guard.base_offset);
            let mut last_gen: Option<u64> = None;
            loop {
                if guard.aborts_consumers() || is_cancelled(cancel) {
                    matched = false;
                    break;
                }
                // Allow the initial poll, but never take a late snapshot, even
                // when every match attempt races with a new generation (steady output must
                // never pin the FIFO consumer turn past the deadline).
                if last_gen.is_some() && Instant::now() >= deadline {
                    matched = false;
                    break;
                }
                let current_gen = guard.generation;
                if last_gen != Some(current_gen) {
                    let (raw, window_start_offset, prev_byte, end_offset, snap_gen) =
                        guard.snapshot_window_raw_from(scan_cursor, multiline);
                    last_gen = Some(snap_gen);
                    if !raw.is_empty() {
                        drop(guard);
                        if let Some(hook) = after_snapshot_hook {
                            hook();
                        }
                        let raw_split = start_cursor.map(|fixed_start| {
                            if fixed_start <= window_start_offset {
                                0
                            } else {
                                (fixed_start - window_start_offset).min(raw.len() as u64) as usize
                            }
                        });
                        let pref = crate::encoding::fallback_preference_from_env_map(None);
                        let (decoded, decoded_split) =
                            decode_window_with_boundary(raw, raw_split, pref);
                        let (cleaned, cleaned_split) = match decoded_split {
                            Some(split) => {
                                let (c, s) = output::strip_ansi_with_offset(&decoded, split);
                                (c, Some(s))
                            }
                            None if decoded.as_bytes().contains(&0x1b) => {
                                (output::strip_ansi(&decoded), None)
                            }
                            None => (decoded, None),
                        };
                        // A stale, overlapping pattern can cost thousands of find_at
                        // calls in one snapshot. Check the budget between probes.
                        let mut first = true;
                        let can_probe = || {
                            !is_cancelled(cancel)
                                && (std::mem::take(&mut first) || Instant::now() < deadline)
                        };
                        let is_hit = if prev_byte == b'\n' {
                            regex_matches_with_min_pos(
                                matcher,
                                cleaned.as_bytes(),
                                0,
                                cleaned_split,
                                can_probe,
                            )
                        } else {
                            let mut guarded = Vec::with_capacity(cleaned.len() + 1);
                            guarded.push(prev_byte);
                            guarded.extend_from_slice(cleaned.as_bytes());
                            regex_matches_with_min_pos(
                                matcher,
                                &guarded,
                                1,
                                cleaned_split.map(|s| s + 1),
                                can_probe,
                            )
                        };
                        if is_hit {
                            matched = true;
                            guard = lock_unpoisoned(lock);
                            break;
                        }
                        scan_cursor = end_offset;
                        guard = lock_unpoisoned(lock);
                        if guard.generation != snap_gen {
                            continue;
                        }
                    } else {
                        scan_cursor = end_offset;
                    }
                }
                if guard.is_fully_finished() {
                    matched = false;
                    break;
                }
                let now = Instant::now();
                if now >= deadline {
                    matched = false;
                    break;
                }
                let rem = deadline.saturating_duration_since(now);
                let wait_step = if cancel.is_some() {
                    rem.min(Duration::from_millis(25))
                } else {
                    rem
                };
                let (ng, _) = wait_timeout_unpoisoned(cvar, guard, wait_step);
                guard = ng;
            }
            finish_wait(guard, cancel, matched)
        }
    }
}

impl Drop for SessionManager {
    fn drop(&mut self) {
        let drained: Vec<Session> = {
            let mut guard = lock_unpoisoned(&self.sessions);
            guard.drain().map(|(_, s)| s).collect()
        };
        for sess in drained {
            shutdown_session(sess, CloseReason::Killed);
        }
    }
}

/// Windows env keys are case-insensitive; unix keys are exact (`path` is not `PATH`).
fn env_key_matches(k: &OsString, key: &str) -> bool {
    if cfg!(windows) {
        k.to_string_lossy().eq_ignore_ascii_case(key)
    } else {
        k.as_os_str() == key
    }
}

fn get_env_case_insensitive(env: &HashMap<OsString, OsString>, key: &str) -> Option<String> {
    env.iter()
        .find(|(k, _)| env_key_matches(k, key))
        .map(|(_, v)| v.to_string_lossy().into_owned())
}

fn set_env_case_insensitive(env: &mut HashMap<OsString, OsString>, key: &str, val: &str) {
    let existing: Vec<OsString> = env
        .keys()
        .filter(|k| env_key_matches(k, key))
        .cloned()
        .collect();
    for k in existing {
        env.remove(&k);
    }
    env.insert(OsString::from(key), OsString::from(val));
}

fn eval_session_word(word: &Word, env: &HashMap<OsString, OsString>) -> Option<String> {
    let mut s = String::new();
    for part in word.parts() {
        match part {
            WordPart::Text(t) => s.push_str(t),
            WordPart::Quoted(inner) => {
                for p in inner {
                    match p {
                        WordPart::Text(t) => s.push_str(t),
                        WordPart::Variable(name) => {
                            if let Some(val) = get_env_case_insensitive(env, name) {
                                s.push_str(&val);
                            }
                        }
                        _ => return None,
                    }
                }
            }
            WordPart::Variable(name) => {
                if let Some(val) = get_env_case_insensitive(env, name) {
                    s.push_str(&val);
                }
            }
            _ => return None,
        }
    }
    Some(s)
}

fn try_session_args(words: &[Word], env: &HashMap<OsString, OsString>) -> Option<Vec<String>> {
    let mut out = Vec::with_capacity(words.len());
    for w in words {
        out.push(eval_session_word(w, env)?);
    }
    Some(out)
}

fn is_valid_env_key(key: &str) -> bool {
    !key.is_empty()
        && !key.bytes().next().is_some_and(|b| b.is_ascii_digit())
        && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn resolve_session_command(
    cmd: &str,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SessionLaunch, String> {
    let normalized = shell::preprocess_command(cmd);
    if let Ok(list) = parser::parse(&normalized) {
        if list.items.len() == 1 && !list.items[0].is_async {
            match &list.items[0].sequence {
                Sequence::ShellVar(_) => {
                    return Err(
                        "session command has environment assignments without an executable"
                            .to_string(),
                    );
                }
                Sequence::Pipeline(p) => {
                    if !p.negated {
                        if let PipelineInner::Command(c) = &p.inner {
                            if c.redirect.is_some() {
                                if let CommandInner::Simple(s) = &c.inner {
                                    // `/bin/sh -c` applies env prefixes itself; only cmd.exe cannot.
                                    if cfg!(windows) && !s.env_vars.is_empty() {
                                        return Err(ENV_ASSIGN_CMD_FALLBACK_ERR.to_string());
                                    }
                                }
                            } else {
                                if let CommandInner::Simple(s) = &c.inner {
                                    if s.args.is_empty() {
                                        if !s.env_vars.is_empty() {
                                            return Err(
                                                "session command has environment assignments without an executable"
                                                    .to_string(),
                                            );
                                        }
                                    } else {
                                        let mut eff_env = env.clone();
                                        let mut env_eval_ok = true;
                                        for ev in &s.env_vars {
                                            if let Some(val) = eval_session_word(&ev.value, &eff_env) {
                                                set_env_case_insensitive(&mut eff_env, &ev.name, &val);
                                            } else {
                                                env_eval_ok = false;
                                                break;
                                            }
                                        }
                                        if env_eval_ok {
                                            if let Some(mut parts) = try_session_args(&s.args, &eff_env) {
                                                if parts[0].eq_ignore_ascii_case("env")
                                                    && parts.len() > 1
                                                    && parts[1]
                                                        .split_once('=')
                                                        .is_some_and(|(k, _)| is_valid_env_key(k))
                                                {
                                                    let mut idx = 1usize;
                                                    while idx < parts.len() {
                                                        if let Some((k, v)) = parts[idx].split_once('=')
                                                        {
                                                            if is_valid_env_key(k) {
                                                                set_env_case_insensitive(
                                                                    &mut eff_env,
                                                                    k,
                                                                    v,
                                                                );
                                                                idx += 1;
                                                                continue;
                                                            }
                                                        }
                                                        break;
                                                    }
                                                    if idx >= parts.len() {
                                                        return Err(
                                                            "session command has environment assignments without an executable"
                                                                .to_string(),
                                                        );
                                                    }
                                                    parts.drain(..idx);
                                                }
                                                let prog = runner::resolve_executable(
                                                    OsStr::new(&parts[0]),
                                                    cwd,
                                                    &eff_env,
                                                )?;
                                                let args: Vec<OsString> = parts
                                                    .into_iter()
                                                    .skip(1)
                                                    .map(OsString::from)
                                                    .collect();
                                                return Ok(SessionLaunch::Direct(prog, args, eff_env));
                                            }
                                        }
                                        if !s.env_vars.is_empty() {
                                            return Err(
                                                "session command with env assignments contains unsupported shell expansion"
                                                    .to_string(),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Sequence::BooleanList(_) => {}
            }
        }
    }

    // Fail closed (#133): anything reaching here runs through raw `cmd.exe`, which cannot apply
    // POSIX env prefixes and would report `'KEY' is not recognized`. This also covers commands
    // the parser rejects (e.g. `KEY=VAL node app.js > out.txt 2>&1`).
    if cfg!(windows) && (starts_with_env_assignment(&normalized) || starts_with_env_assignment(cmd)) {
        return Err(ENV_ASSIGN_CMD_FALLBACK_ERR.to_string());
    }
    Ok(SessionLaunch::CmdRaw(cmd.to_string()))
}

/// Whether `cmd` begins with a POSIX `KEY=` assignment word (`[A-Za-z_][A-Za-z0-9_]*=`).
fn starts_with_env_assignment(cmd: &str) -> bool {
    cmd.trim_start()
        .split_once('=')
        .is_some_and(|(key, _)| is_valid_env_key(key))
}

struct DoctorTempFixture {
    path: PathBuf,
}

impl DoctorTempFixture {
    fn create() -> Option<Self> {
        static DOCTOR_SEQ: AtomicU64 = AtomicU64::new(1);
        let pid = std::process::id();
        let seq = DOCTOR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("fastsh_doctor_{pid}_{seq}"));
        let _ = std::fs::remove_dir_all(&dir);
        let sub = dir.join("src");
        std::fs::create_dir_all(&sub).ok()?;
        std::fs::write(
            sub.join("main.rs"),
            "fn main() {\n    println!(\"fastsh doctor probe\");\n}\n",
        )
        .ok()?;
        std::fs::write(
            sub.join("lib.rs"),
            "pub const NAME: &str = \"fastsh\";\npub fn check() -> bool { true }\n",
        )
        .ok()?;
        std::fs::write(
            dir.join("README.md"),
            "# fastsh fixture\nDisposable probe directory for fastsh doctor.\n",
        )
        .ok()?;
        Some(Self { path: dir })
    }
}

impl Drop for DoctorTempFixture {
    fn drop(&mut self) {
        workspace_cache::global().unwatch_root(&self.path);
        workspace_cache::global().invalidate_tree(&self.path);
        if let Ok(canon) = shell::canonicalize_clean(&self.path) {
            if canon != self.path {
                workspace_cache::global().unwatch_root(&canon);
                workspace_cache::global().invalidate_tree(&canon);
            }
        }
        for attempt in 0..10 {
            match std::fs::remove_dir_all(&self.path) {
                Ok(()) => break,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
                Err(_) if attempt + 1 < 10 => {
                    std::thread::sleep(Duration::from_millis(10 * (attempt + 1)));
                }
                Err(_) => break,
            }
        }
    }
}

/// Runs a ~1-second latency profiler + Windows 11 Dev Drive & tool check.
/// `Windows`, `macOS <version>` (from `sw_vers`), or the bare OS name elsewhere.
fn host_os_label() -> String {
    if cfg!(windows) {
        return "Windows".to_string();
    }
    if cfg!(target_os = "macos") {
        let version = std::process::Command::new("/usr/bin/sw_vers")
            .arg("-productVersion")
            .output()
            .ok()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .filter(|v| !v.is_empty());
        return match version {
            Some(v) => format!("macOS {v}"),
            None => "macOS".to_string(),
        };
    }
    std::env::consts::OS.to_string()
}

pub async fn run_doctor() -> String {
    let total_start = Instant::now();
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let exe_path = std::env::current_exe()
        .map(|p| p.display().to_string())
        .unwrap_or_else(|_| "unknown".to_string());
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));

    let mut report = String::new();
    report.push_str("fastsh doctor\n");
    report.push_str("=============\n");
    report.push_str(&format!("Binary:   {exe_path}\n"));
    report.push_str(&format!("OS / CPU: {} · {cpus} logical threads\n", host_os_label()));
    report.push_str(&format!("CWD:      {}\n", cwd.display()));
    report.push_str(&format!("Web search: {}\n", crate::web::search_provider_status()));

    if let Some((root, fs_name, is_refs)) = runner::inspect_volume(&cwd) {
        if !cfg!(windows) {
            report.push_str(&format!("Storage:  {root} ({fs_name})\n"));
        } else if is_refs {
            report.push_str(&format!(
                "Storage:  {root} ({fs_name} Dev Drive — optimal for fast builds & Defender async scan)\n"
            ));
        } else {
            report.push_str(&format!(
                "Storage:  {root} ({fs_name} — tip: a Windows 11 ReFS Dev Drive or Defender folder exclusion cuts antivirus scan pauses on tiny spawns)\n"
            ));
        }
    }

    // Isolate all filesystem probes inside a tiny disposable temp fixture so `fastsh doctor`
    // never triggers repo-wide `rg` or `ls` walks on arbitrary `cwd`.
    let fixture = DoctorTempFixture::create();
    let probe_cwd: Option<String> = fixture
        .as_ref()
        .map(|f| f.path.to_string_lossy().into_owned())
        .or_else(|| Some(std::env::temp_dir().to_string_lossy().into_owned()));
    let probe_cwd_ref = probe_cwd.as_deref();

    // Warmup
    let _ = shell::run_command("echo ok", probe_cwd_ref, None).await;

    // 1. Built-in latency (5 runs)
    let mut builtin_samples = Vec::with_capacity(5);
    for _ in 0..5 {
        let t = Instant::now();
        let _ = shell::run_command("echo ok", probe_cwd_ref, None).await;
        builtin_samples.push(t.elapsed().as_secs_f64() * 1000.0);
    }
    builtin_samples.sort_by(|a, b| a.total_cmp(b));
    let builtin_med = builtin_samples[2];

    // 2. Built-in 12x parallel burst (against tiny disposable fixture)
    let jobs: Vec<BatchJob> = (0..12)
        .map(|_| BatchJob {
            id: None,
            cmd: "ls . | wc -l".to_string(),
            cwd: probe_cwd.clone(),
            timeout_ms: None,
            after: Vec::new(),
            after_any: Vec::new(),
            reserve_output_bytes: None,
        })
        .collect();
    let burst_out = shell::run_batch(jobs, None).await;

    // 2b. Piped rg self-check & 6x parallel rg (cold vs warm cache on tiny disposable fixture)
    let pipe_rg = shell::run_command("echo fastsh_ok | rg fastsh_ok", probe_cwd_ref, None).await;
    let pipe_ok = pipe_rg
        .map(|o| o.exit_code == 0 && o.stdout.trim() == "fastsh_ok")
        .unwrap_or(false);
    let rg_jobs: Vec<BatchJob> = (0..6)
        .map(|_| BatchJob {
            id: None,
            cmd: "rg -c \"fastsh\" .".to_string(),
            cwd: probe_cwd.clone(),
            timeout_ms: Some(5000),
            after: Vec::new(),
            after_any: Vec::new(),
            reserve_output_bytes: None,
        })
        .collect();
    let rg_cold = shell::run_batch(rg_jobs.clone(), None).await;
    let rg_warm = shell::run_batch(rg_jobs, None).await;

    let temp_cwd = std::env::temp_dir().to_string_lossy().into_owned();
    let temp_cwd_ref = Some(temp_cwd.as_str());

    // 3. External native spawn latency (5 runs — run in temp_dir so child CWD handles never lock `fixture`)
    // On unix only successful spawns count, so a missing probe binary cannot pose as a fast one.
    let (ext_cmd, ext_label, baseline_cmd, baseline_label) = if cfg!(windows) {
        (
            "cmd /c exit 0",
            "external (cmd /c exit, median 5):  ",
            "powershell -NoProfile -NonInteractive -Command exit 0",
            "powershell 5.1 (-NoProfile):       ",
        )
    } else {
        (
            "/usr/bin/true",
            "external (/usr/bin/true, median 5):",
            "/bin/sh -c 'exit 0'",
            "sh baseline (/bin/sh -c):         ",
        )
    };
    let mut ext_samples = Vec::with_capacity(5);
    for _ in 0..5 {
        let t = Instant::now();
        let res = shell::run_command(ext_cmd, temp_cwd_ref, None).await;
        let ms = t.elapsed().as_secs_f64() * 1000.0;
        if cfg!(windows) || res.is_ok_and(|o| o.exit_code == 0) {
            ext_samples.push(ms);
        }
    }
    ext_samples.sort_by(|a, b| a.total_cmp(b));
    let ext_note = match ext_samples.get(ext_samples.len() / 2) {
        Some(med) => format!("{med:.2} ms"),
        None => "unavailable".to_string(),
    };

    // 4. Shell baseline (1 run — run in temp_dir so powershell/conhost handles never lock `fixture`)
    let ps_t = Instant::now();
    let ps_res = shell::run_command(baseline_cmd, temp_cwd_ref, Some(5000)).await;
    let ps_ms = ps_t.elapsed().as_secs_f64() * 1000.0;
    let ps_note = match ps_res {
        Ok(o) if o.exit_code == 0 => {
            let ratio = ps_ms / builtin_med.max(0.05);
            format!("{ps_ms:.1} ms ({ratio:.0}x slower than fastsh built-in)")
        }
        _ => "unavailable".to_string(),
    };

    let (tc, ec, lb, hits, misses) = workspace_cache::global().stats_summary();
    drop(fixture);

    report.push_str("\nLatency check:\n");
    report.push_str(&format!("  built-in (echo ok, median of 5): {builtin_med:.2} ms\n"));
    report.push_str(&format!(
        "  built-in 12x parallel burst:       {} ms\n",
        burst_out.total_elapsed_ms
    ));
    report.push_str(&format!(
        "  6x parallel rg (cold -> warm):     {} ms -> {} ms\n",
        rg_cold.total_elapsed_ms, rg_warm.total_elapsed_ms
    ));
    report.push_str(&format!(
        "  piped `| rg` self-test:            {}\n",
        if pipe_ok { "PASS" } else { "FAIL" }
    ));
    report.push_str(&format!("  {ext_label}{ext_note}\n"));
    report.push_str(&format!("  {baseline_label}{ps_note}\n"));
    report.push_str(&format!(
        "  workspace cache:                   enabled={} (trees={}, entries={}, lru={}KB, hits={}, misses={})\n",
        workspace_cache::global().is_enabled(),
        tc,
        ec,
        lb / 1024,
        hits,
        misses
    ));

    report.push_str("\nTools on PATH:\n");
    for tool in ["git", "python", "node", "cargo"] {
        match which::which(tool) {
            Ok(p) => report.push_str(&format!("  {tool:<7} -> {}\n", p.display())),
            Err(_) => report.push_str(&format!("  {tool:<7} -> not found\n")),
        }
    }

    let total_ms = total_start.elapsed().as_millis();
    report.push_str(&format!("\n[{total_ms}ms · doctor]"));
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Session fixtures: Windows keeps the original cmd.exe strings; unix uses `/bin/sh` equivalents.
    mod fx {
        pub const BANNER_SLEEP: &str = if cfg!(windows) {
            "cmd /c echo BEFORE_TOKEN & ping -n 2 127.0.0.1 >nul"
        } else {
            "sh -c 'echo BEFORE_TOKEN; sleep 1'"
        };
        pub const ECHO_NO_RUN: &str = if cfg!(windows) {
            "cmd /c echo should_not_run"
        } else {
            "sh -c 'echo should_not_run'"
        };
        pub const EXIT0: &str = if cfg!(windows) { "cmd /c exit 0" } else { "sh -c 'exit 0'" };
        pub const EXIT2: &str = if cfg!(windows) { "cmd /c exit 2" } else { "sh -c 'exit 2'" };
        pub const EXIT7: &str = if cfg!(windows) { "cmd /c exit 7" } else { "sh -c 'exit 7'" };
        pub const SLEEP3: &str = if cfg!(windows) {
            "cmd /c ping -n 4 127.0.0.1 >nul"
        } else {
            "sleep 3"
        };
        pub const SLEEP4: &str = if cfg!(windows) {
            "cmd /c ping -n 5 127.0.0.1 >nul"
        } else {
            "sleep 4"
        };
        pub const OUT_ERR_EXIT3: &str = if cfg!(windows) {
            "cmd /c \"echo SESS_OUT & echo SESS_ERR 1>&2 & exit 3\""
        } else {
            "sh -c 'echo SESS_OUT; echo SESS_ERR 1>&2; exit 3'"
        };
        /// Interactive shell fed by stdin.
        pub const REPL: &str = if cfg!(windows) { "cmd /q" } else { "sh" };
        /// CRLF output: `DONE_STEP\r\nPS_READY`.
        pub const CRLF_STEPS: &str = if cfg!(windows) {
            "cmd /c echo DONE_STEP&&echo PS_READY"
        } else {
            "sh -c \"printf 'DONE_STEP\\r\\nPS_READY\\r\\n'\""
        };
        pub const START_BANNER: &str = if cfg!(windows) {
            r#"cmd /c "ping -n 1 127.0.0.1 >nul & echo START_BANNER_77""#
        } else {
            "sh -c 'sleep 0.2; echo START_BANNER_77'"
        };
        pub const REAP_FINAL: &str = if cfg!(windows) {
            r#"cmd /c "ping -n 2 127.0.0.1 >nul & echo REAP_FINAL_77""#
        } else {
            "sh -c 'sleep 1; echo REAP_FINAL_77'"
        };
        pub const ENV_PORT: &str = if cfg!(windows) {
            "PORT=3456 cmd /c \"echo PORT=%PORT% & ping -n 2 127.0.0.1 >nul\""
        } else {
            "PORT=3456 sh -c 'echo PORT=$PORT; sleep 1'"
        };
        pub const URL_ARGS: &str = if cfg!(windows) {
            "cmd /c echo http://127.0.0.1:3000/q?a=1 item[0]"
        } else {
            "sh -c 'echo http://127.0.0.1:3000/q?a=1 item[0]'"
        };
        pub const QUERY_BRACKET: &str = if cfg!(windows) {
            "cmd /c echo query?x=1 arr[0]"
        } else {
            "sh -c 'echo query?x=1 arr[0]'"
        };
        macro_rules! repl_ready {
            ($name:ident, $tok:literal) => {
                /// Interactive shell that first prints the ready token.
                pub const $name: &str = if cfg!(windows) {
                    concat!(r#"cmd /Q /K "echo "#, $tok, "\"")
                } else {
                    concat!("sh -c 'echo ", $tok, "; exec sh'")
                };
            };
        }
        repl_ready!(REPL_LIVE_READY, "LIVE_READY");
        repl_ready!(REPL_SESS_READY, "SESS_READY");
        repl_ready!(REPL_S1_READY, "S1_READY");
        repl_ready!(REPL_S2_READY, "S2_READY");
        repl_ready!(REPL_ADM_READY, "ADM_READY");
        repl_ready!(REPL_INPUT_READY, "INPUT_READY");
        repl_ready!(REPL_CURSOR_READY, "CURSOR_READY");
        repl_ready!(REPL_Q_READY, "Q_READY");
        repl_ready!(REPL_KR_READY, "KR_READY");
    }

    #[test]
    fn session_start_wait_for_banner_and_kill_work() {
        let mgr = SessionManager::new();
        let out = mgr
            .start_with_root_opts(
                fx::BANNER_SLEEP,
                None,
                None,
                Some("BEFORE_TOKEN"),
                Some(3000),
            )
            .unwrap();
        assert!(out.contains("BEFORE_TOKEN"));
        assert!(!out.contains("wait_for timed out"));
        let id = out
            .split_whitespace()
            .nth(1)
            .expect("session id")
            .to_string();
        let killed = mgr.kill(&id).unwrap();
        assert!(killed.contains("killed"));
    }

    #[test]
    fn kill_unblocks_full_stdin_pipe_writer_without_deadlock() {
        let mgr = Arc::new(SessionManager::new());
        let out = mgr
            .start_with_root_opts(
                fx::SLEEP3,
                None,
                None,
                None,
                Some(200),
            )
            .unwrap();
        let id = out
            .split_whitespace()
            .nth(1)
            .expect("session id")
            .to_string();

        let mgr_writer = mgr.clone();
        let id_writer = id.clone();
        let writer_handle = thread::spawn(move || {
            let big = "x".repeat(128 * 1024);
            mgr_writer.write(&id_writer, &big)
        });

        thread::sleep(Duration::from_millis(120));
        let t0 = Instant::now();
        let killed = mgr.kill(&id).unwrap();
        assert!(killed.contains("killed"));
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "kill took too long ({:?})",
            t0.elapsed()
        );
        let write_res = writer_handle.join().unwrap();
        assert!(write_res.is_err(), "expected blocked write to fail once killed");
    }

    #[test]
    fn wait_for_port_rejects_preexisting_listener_and_exited_process_never_false_matches() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let mgr = SessionManager::new();

        // Pre-existing listener must fail before spawning.
        let err = mgr
            .start_with_root_opts(
                fx::ECHO_NO_RUN,
                None,
                None,
                Some(&format!("port:{port}")),
                Some(1000),
            )
            .unwrap_err();
        assert!(
            err.contains("already has an active listener"),
            "unexpected error: {err}"
        );
        drop(listener);

        // Exited process must NOT false-positive match even if a listener appears right after exit,
        // and must return exited promptly without 120ms/iter loopback SYN stalls.
        let t0 = Instant::now();
        let out = mgr
            .start_with_root_opts(
                fx::EXIT7,
                None,
                None,
                Some(&format!("port:{port}")),
                Some(2000),
            )
            .unwrap();
        assert!(out.contains("exited 7"), "expected exited 7, got: {out}");
        assert!(
            t0.elapsed() < Duration::from_millis(900),
            "port wait on exited process took too long: {:?}",
            t0.elapsed()
        );
    }

    #[test]
    fn max_sessions_enforced_auto_reaps_exited_and_list_works() {
        let mgr = SessionManager::with_max_sessions(2);
        assert!(mgr.list().unwrap().contains("0 sessions"));

        let s1 = mgr
            .start_with_root_opts(fx::SLEEP4, None, None, None, Some(20))
            .unwrap();
        let id1 = s1.split_whitespace().nth(1).unwrap().to_string();
        let s2 = mgr
            .start_with_root_opts(fx::SLEEP4, None, None, None, Some(20))
            .unwrap();
        let id2 = s2.split_whitespace().nth(1).unwrap().to_string();

        let listed = mgr.list().unwrap();
        assert!(listed.contains(&id1) && listed.contains(&id2) && listed.contains("running"));
        assert!(listed.contains("2 sessions"));

        // 3rd live session must fail with MAX_SESSIONS limit.
        let err = mgr
            .start_with_root_opts(fx::SLEEP4, None, None, None, Some(20))
            .unwrap_err();
        assert!(err.contains("maximum active sessions"), "got: {err}");

        mgr.kill(&id1).unwrap();
        mgr.kill(&id2).unwrap();

        // Start 2 short-lived sessions that exit quickly, then start a 3rd: auto-reap must free slots!
        let _ = mgr
            .start_with_root_opts(fx::EXIT0, None, None, None, Some(200))
            .unwrap();
        let _ = mgr
            .start_with_root_opts(fx::EXIT0, None, None, None, Some(200))
            .unwrap();
        // Wait briefly for watch_threads to record exit.
        let dl = Instant::now() + Duration::from_secs(2);
        while Instant::now() < dl {
            if mgr.list().map(|l| l.contains("exited 0")).unwrap_or(false) {
                break;
            }
            thread::sleep(Duration::from_millis(15));
        }
        let s5 = mgr
            .start_with_root_opts(fx::EXIT0, None, None, None, Some(200))
            .unwrap();
        assert!(s5.contains("started"));
    }

    #[test]
    fn session_manager_drop_handles_poisoned_mutex_without_panic() {
        let mgr = Arc::new(SessionManager::new());
        let _ = mgr
            .start_with_root_opts(fx::SLEEP4, None, None, None, Some(20))
            .unwrap();
        let mgr_poison = mgr.clone();
        let _ = thread::spawn(move || {
            let _guard = mgr_poison.sessions.lock().unwrap();
            panic!("intentional poison");
        })
        .join();
        assert!(mgr.sessions.is_poisoned());
        // Dropping mgr must terminate child job via lock_unpoisoned without panicking.
        drop(mgr);
    }

    #[test]
    fn session_streams_stdout_and_stderr_and_records_fast_exit_via_managed_child() {
        let mgr = SessionManager::new();
        let mut combined = mgr
            .start_with_root_opts(
                fx::OUT_ERR_EXIT3,
                None,
                None,
                None,
                Some(1500),
            )
            .unwrap();
        let id = combined.split_whitespace().nth(1).unwrap().to_string();
        let dl = Instant::now() + Duration::from_secs(3);
        while !combined.contains("exited 3") && Instant::now() < dl {
            let chunk = mgr.read_opts(&id, Some(500), None, None).unwrap();
            combined.push('\n');
            combined.push_str(&chunk);
        }
        assert!(combined.contains("SESS_OUT"), "missing stdout: {combined:?}");
        assert!(combined.contains("SESS_ERR"), "missing stderr: {combined:?}");
        assert!(combined.contains("exited 3"), "expected exited 3: {combined:?}");
        let listed = mgr.list().unwrap();
        assert!(listed.contains("exited 3"), "list missing exited 3: {listed:?}");
    }

    #[test]
    fn session_interactive_write_and_read_roundtrip() {
        let mgr = SessionManager::new();
        let started = mgr
            .start_with_root_opts(fx::REPL, None, None, None, Some(150))
            .unwrap();
        let id = started.split_whitespace().nth(1).unwrap().to_string();

        let echoed = mgr
            .write_opts(
                &id,
                "echo PING_ROUNDTRIP\r\n",
                Some(2000),
                Some("PING_ROUNDTRIP"),
                Some(2000),
            )
            .unwrap();
        assert!(echoed.contains("PING_ROUNDTRIP"), "got: {echoed:?}");
        assert!(!echoed.contains("wait_for timed out"), "got: {echoed:?}");

        let killed = mgr.kill(&id).unwrap();
        assert!(killed.contains("killed"), "got: {killed:?}");
    }

    #[test]
    fn wait_for_timeout_footer_reminds_caller_session_still_running_on_start_read_write() {
        let mgr = SessionManager::new();
        let started = mgr
            .start_with_root_opts(
                fx::SLEEP4,
                None,
                None,
                Some("NEVER_MATCHES"),
                Some(80),
            )
            .unwrap();
        let id = started.split_whitespace().nth(1).unwrap().to_string();
        assert!(started.contains("wait_for timed out"), "got: {started:?}");
        assert!(started.contains("session still running"), "got: {started:?}");
        assert!(
            started.contains(&format!("session(action=\"kill\", id=\"{id}\")")),
            "got: {started:?}"
        );

        let read_out = mgr
            .read_opts(&id, None, Some("NEVER_MATCHES"), Some(80))
            .unwrap();
        assert!(read_out.contains("wait_for timed out"), "got: {read_out:?}");
        assert!(read_out.contains("session still running"), "got: {read_out:?}");
        assert!(
            read_out.contains(&format!("session(action=\"kill\", id=\"{id}\")")),
            "got: {read_out:?}"
        );
        mgr.kill(&id).unwrap();

        let repl = mgr
            .start_with_root_opts(fx::REPL, None, None, None, Some(150))
            .unwrap();
        let repl_id = repl.split_whitespace().nth(1).unwrap().to_string();
        let write_out = mgr
            .write_opts(
                &repl_id,
                "rem quiet\r\n",
                None,
                Some("NEVER_MATCHES"),
                Some(80),
            )
            .unwrap();
        assert!(write_out.contains("wait_for timed out"), "got: {write_out:?}");
        assert!(write_out.contains("session still running"), "got: {write_out:?}");
        assert!(
            write_out.contains(&format!("session(action=\"kill\", id=\"{repl_id}\")")),
            "got: {write_out:?}"
        );
        mgr.kill(&repl_id).unwrap();

        // Exited process must report `exited <code>`, never `session still running`.
        let exited = mgr
            .start_with_root_opts(fx::EXIT2, None, None, Some("NEVER_MATCHES"), Some(5000))
            .unwrap();
        assert!(exited.contains("exited 2"), "got: {exited:?}");
        assert!(!exited.contains("session still running"), "got: {exited:?}");
    }

    #[test]
    fn session_routes_env_vars_and_question_bracket_args_without_raw_cmd() {
        let base = std::env::temp_dir().join(format!(
            "fastsh_session_route_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let npm_name = if cfg!(windows) { "npm.cmd" } else { "npm" };
        let npm_shim = base.join(npm_name);
        let npm_body = if cfg!(windows) {
            "@echo off\r\necho PORT=%PORT% ARGS=%*\r\n"
        } else {
            "#!/bin/sh\necho PORT=$PORT ARGS=$*\n"
        };
        std::fs::write(&npm_shim, npm_body).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&npm_shim, std::fs::Permissions::from_mode(0o755)).unwrap();
        }

        let mut env = runner::cached_process_env();
        let orig_path = env
            .iter()
            .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATH"))
            .map(|(_, v)| v.to_string_lossy().into_owned())
            .unwrap_or_default();
        let new_path = format!(
            "{}{}{orig_path}",
            base.display(),
            if cfg!(windows) { ';' } else { ':' }
        );
        set_env_case_insensitive(&mut env, "PATH", &new_path);
        set_env_case_insensitive(&mut env, "port", "9999");

        match resolve_session_command("PORT=3000 npm run dev", &base, &env).unwrap() {
            SessionLaunch::Direct(prog, args, launch_env) => {
                assert!(
                    prog.file_name()
                        .is_some_and(|n| n.to_string_lossy().eq_ignore_ascii_case(npm_name)),
                    "unexpected prog: {}",
                    prog.display()
                );
                assert_eq!(
                    args,
                    vec![OsString::from("run"), OsString::from("dev")]
                );
                assert_eq!(
                    get_env_case_insensitive(&launch_env, "PORT").as_deref(),
                    Some("3000")
                );
            }
            SessionLaunch::CmdRaw(raw) => {
                panic!("PORT=3000 npm run dev must NOT fall back to CmdRaw: {raw}");
            }
        }

        match resolve_session_command("env PORT=4567 HOST=127.0.0.1 npm run dev", &base, &env)
            .unwrap()
        {
            SessionLaunch::Direct(prog, args, launch_env) => {
                assert!(prog.ends_with(npm_name));
                assert_eq!(
                    args,
                    vec![OsString::from("run"), OsString::from("dev")]
                );
                assert_eq!(
                    get_env_case_insensitive(&launch_env, "PORT").as_deref(),
                    Some("4567")
                );
                assert_eq!(
                    get_env_case_insensitive(&launch_env, "HOST").as_deref(),
                    Some("127.0.0.1")
                );
            }
            SessionLaunch::CmdRaw(raw) => {
                panic!("env prefix must route via Direct: {raw}");
            }
        }

        match resolve_session_command(
            fx::URL_ARGS,
            &base,
            &env,
        )
        .unwrap()
        {
            SessionLaunch::Direct(_, args, _) => {
                let expected: Vec<&str> = if cfg!(windows) {
                    vec!["/c", "echo", "http://127.0.0.1:3000/q?a=1", "item[0]"]
                } else {
                    vec!["-c", "echo http://127.0.0.1:3000/q?a=1 item[0]"]
                };
                assert_eq!(args, expected.into_iter().map(OsString::from).collect::<Vec<_>>());
            }
            SessionLaunch::CmdRaw(raw) => {
                panic!("?/[ args must NOT fall back to CmdRaw: {raw}");
            }
        }

        assert!(
            resolve_session_command("PORT=3000", &base, &env).is_err(),
            "bare env assignment without command must error"
        );

        let mgr = SessionManager::new();
        let started = mgr
            .start_with_root_opts(
                fx::ENV_PORT,
                None,
                None,
                Some("PORT=3456"),
                Some(3000),
            )
            .unwrap();
        assert!(started.contains("PORT=3456"), "got: {started:?}");
        let id = started.split_whitespace().nth(1).unwrap().to_string();
        let _ = mgr.kill(&id);

        let qb = mgr
            .start_with_root_opts(
                fx::QUERY_BRACKET,
                None,
                None,
                Some(r"query\?x=1 arr\[0\]"),
                Some(3000),
            )
            .unwrap();
        assert!(qb.contains("query?x=1 arr[0]"), "got: {qb:?}");

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn ring_buffer_overflow_never_splits_multibyte_utf8_chars() {
        let mut st = SessionOutputState {
            buf: VecDeque::new(),
            base_offset: 0,
            exited: false,
            exit_code: None,
            stdout_eof: false,
            stderr_eof: false,
            generation: 0,
            ..Default::default()
        };

        // Mix 2-byte (`é`), 3-byte (`漢`), 4-byte (`🚀`), and ASCII across tiny ring cap.
        let chunks = ["aé漢", "🚀bc", "漢字é", "🚀xy"];
        for chunk in chunks {
            st.push_bytes_with_cap(chunk.as_bytes(), 10);
            let snap = st.snapshot_string();
            assert!(
                !snap.contains('\u{FFFD}'),
                "ring overflow split UTF-8 char: {snap:?}"
            );
            let raw: Vec<u8> = st.buf.iter().copied().collect();
            assert!(
                std::str::from_utf8(&raw).is_ok(),
                "ring buffer is not valid UTF-8: {raw:?}"
            );
        }

        // Single push larger than ring cap.
        let big = "漢🚀é".repeat(10);
        st.push_bytes_with_cap(big.as_bytes(), 16);
        let drained = st.drain_string();
        assert!(
            !drained.contains('\u{FFFD}'),
            "oversized push split UTF-8 char: {drained:?}"
        );
        assert!(st.buf.is_empty());

        // Split multi-byte char across two non-overflowing pushes stays intact.
        let han = "漢".as_bytes();
        st.push_bytes_with_cap(&han[..2], 64);
        st.push_bytes_with_cap(&han[2..], 64);
        assert_eq!(st.drain_string(), "漢");
    }

    #[test]
    fn incremental_regex_scan_cursor_handles_large_chunks_splits_ansi_and_anchors() {
        let mut st = SessionOutputState {
            buf: VecDeque::new(),
            base_offset: 0,
            exited: false,
            exit_code: None,
            stdout_eof: false,
            stderr_eof: false,
            generation: 0,
            ..Default::default()
        };

        // 1. Push 256 KB of noise in 1 KB chunks; incremental window stays bounded O(1) per chunk.
        let line = format!("{}\n", "noisy_log_line_0123456789abcdef".repeat(32));
        let mut cursor = 0u64;
        for _ in 0..256 {
            st.push_bytes(line.as_bytes());
            let (win, prev_byte, end, _) = st.snapshot_window_from(cursor, false);
            assert_eq!(prev_byte, b'\n');
            assert!(
                win.len() <= REGEX_SCAN_OVERLAP_BYTES + line.len() + 256,
                "window unexpectedly grew to {} bytes (O(N^2) regression)",
                win.len()
            );
            cursor = end;
        }
        st.push_bytes(b"READY_TOKEN\n");
        let (win, prev_byte, _, _) = st.snapshot_window_from(cursor, false);
        assert_eq!(prev_byte, b'\n');
        assert!(win.contains("READY_TOKEN"));

        // 2. Live wait_for_session_condition with split token, split ANSI, and ^-anchor.
        let shared = Arc::new((
            Mutex::new(SessionOutputState {
                buf: VecDeque::new(),
                base_offset: 0,
                exited: false,
                exit_code: None,
                stdout_eof: false,
                stderr_eof: false,
                generation: 0,
                ..Default::default()
            }),
            Condvar::new(),
        ));
        let sh_bg = shared.clone();
        let writer = thread::spawn(move || {
            let push = |bytes: &[u8]| {
                let (lock, cvar) = &*sh_bg;
                let mut g = lock_unpoisoned(lock);
                g.push_bytes(bytes);
                cvar.notify_all();
            };
            // Long >4 KB line containing "ANCHORED" mid-line must NOT match `^ANCHORED$`.
            let long_prefix = "x".repeat(5000);
            push(long_prefix.as_bytes());
            thread::sleep(Duration::from_millis(15));
            push(b"ANCHORED\n");
            thread::sleep(Duration::from_millis(15));
            // Split ANSI + token across chunks on its own line.
            push(b"\x1b[32");
            thread::sleep(Duration::from_millis(15));
            push(b"mANC");
            thread::sleep(Duration::from_millis(15));
            push(b"HORED\x1b[0m\n");
        });

        let spec = parse_wait_for("^ANCHORED$").unwrap();
        let (out, _, _, matched) = wait_for_session_condition(&shared, &spec, 2000, None, None);
        writer.join().unwrap();
        assert!(matched, "expected ^ANCHORED$ to match on its own line");
        assert!(out.contains("x".repeat(100).as_str()));
    }

    #[tokio::test]
    async fn doctor_is_isolated_from_cwd_and_excludes_domain_tools() {
        let report = run_doctor().await;
        assert!(report.contains("fastsh doctor"), "got: {report}");
        assert!(
            report.contains("piped `| rg` self-test:") && report.contains("PASS"),
            "missing piped | rg PASS marker: {report}"
        );
        assert!(
            !report.to_ascii_lowercase().contains("rojo"),
            "domain-specific tool should be removed from doctor: {report}"
        );
        let leftover: Vec<_> = std::fs::read_dir(std::env::temp_dir())
            .into_iter()
            .flatten()
            .flatten()
            .filter(|e| {
                e.file_name()
                    .to_string_lossy()
                    .starts_with(&format!("fastsh_doctor_{}_", std::process::id()))
            })
            .collect();
        assert!(
            leftover.is_empty(),
            "doctor left behind temp fixture(s): {leftover:?}"
        );
    }

    #[cfg(windows)]
    #[test]
    fn wait_for_respects_start_cursor_and_cancel_and_rejects_env_with_redirect() {
        let shared = Arc::new((
            Mutex::new(SessionOutputState {
                buf: VecDeque::new(),
                base_offset: 0,
                exited: false,
                exit_code: None,
                stdout_eof: false,
                stderr_eof: false,
                generation: 0,
                ..Default::default()
            }),
            Condvar::new(),
        ));
        {
            let mut st = lock_unpoisoned(&shared.0);
            st.push_bytes(b"READY\n");
        }
        let cursor_after_old = lock_unpoisoned(&shared.0).end_offset();

        // Pre-existing "READY" before start_cursor must NOT match, and cancel unblocks promptly.
        let cancel = Arc::new(AtomicBool::new(false));
        let cancel_bg = cancel.clone();
        let bg = thread::spawn(move || {
            thread::sleep(Duration::from_millis(40));
            cancel_bg.store(true, Ordering::Relaxed);
        });
        let spec = parse_wait_for("READY").unwrap();
        let t0 = Instant::now();
        let (_, _, _, matched) =
            wait_for_session_condition(&shared, &spec, 5000, Some(cursor_after_old), Some(&cancel));
        bg.join().unwrap();
        assert!(!matched, "stale pre-cursor READY must not match");
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "cancellation should exit wait_for well before 5s cap"
        );

        // Inline KEY=VAL + shell redirect returns a clear error instead of silent cmd.exe failure.
        let env = runner::cached_process_env();
        let err = match resolve_session_command("FOO=1 echo hi > out.txt", &std::env::temp_dir(), &env)
        {
            Err(e) => e,
            Ok(_) => panic!("KEY=VAL with redirect must error cleanly"),
        };
        assert!(err.contains("KEY=VAL"), "got: {err}");
    }

    #[test]
    fn split_utf8_does_not_reclassify_an_old_marker_under_fallback() {
        use crate::encoding::FallbackPreference::{Disabled, Explicit};
        let WaitForSpec::Regex(marker) = parse_wait_for("STALE").unwrap() else {
            unreachable!()
        };
        let old = "éSTALE";
        for pref in [Disabled, Explicit(encoding_rs::GBK)] {
            let mut raw = old.as_bytes().to_vec();
            // E4 B8 alone is already a valid GBK prompt. After AD arrives
            // all three bytes belong to one UTF-8 scalar in either mode.
            let partial = if pref == Disabled {
                "éSTALE"
            } else {
                "éSTALE涓"
            };
            for (chunk, expected, fresh) in [
                (&[0xe4, 0xb8][..], partial, false),
                (&[0xad], "éSTALE中", false),
                (b"STA", "éSTALE中STA", false),
                (b"LE", "éSTALE中STALE", true),
            ] {
                raw.extend_from_slice(chunk);
                let (text, boundary) =
                    decode_window_with_boundary(raw.clone(), Some(old.len()), pref);
                assert_eq!(boundary, Some(old.len()));
                assert_eq!(text, expected);
                let hit = regex_matches_with_min_pos(&marker, text.as_bytes(), 0, boundary, || true);
                assert_eq!(hit, fresh, "{text:?}");
            }
        }
    }

    #[test]
    fn complete_codepage_prompts_match_without_a_following_chunk() {
        use crate::encoding::FallbackPreference::Explicit;
        use encoding_rs::{GBK, WINDOWS_1252};
        for (enc, bytes, prompt) in [
            (WINDOWS_1252, &[233][..], "é"),
            (GBK, &[228, 184], "涓"),
            (GBK, &[214, 208], "中"),
        ] {
            let WaitForSpec::Regex(marker) = parse_wait_for(prompt).unwrap() else {
                unreachable!()
            };
            for old in ["", "STALE"] {
                let raw = [old.as_bytes(), bytes].concat();
                let (text, split) =
                    decode_window_with_boundary(raw, Some(old.len()), Explicit(enc));
                assert_eq!(text, format!("{old}{prompt}"));
                assert_eq!(split, Some(old.len()));
                assert!(regex_matches_with_min_pos(
                    &marker,
                    text.as_bytes(),
                    0,
                    split,
                    || true
                ));
            }
        }
        // A split inside the ambiguous suffix may be inside a two-byte
        // character (GBK) or just after a complete one (Windows-1252).
        let raw = vec![228, 184];
        assert_eq!(
            decode_window_with_boundary(raw.clone(), Some(1), Explicit(GBK)),
            ("涓".to_owned(), Some(0))
        );
        assert_eq!(
            decode_window_with_boundary(raw, Some(1), Explicit(WINDOWS_1252)),
            ("ä¸".to_owned(), Some("ä".len()))
        );
        assert_eq!(
            decode_window_with_boundary(vec![228], Some(0), Explicit(GBK)),
            (String::new(), Some(0))
        );
    }

    #[test]
    fn fallback_boundary_tracks_decoder_state_and_partial_code_units() {
        use crate::encoding::FallbackPreference::{Disabled, Explicit};
        let gbk = Explicit(encoding_rs::GBK);
        // The prefix alone is valid UTF-8. The full input requires GBK.
        let raw = b"\xc3\xa9STALE\xd6\xd0";
        for offset in [7, 8] {
            let (text, boundary) = decode_window_with_boundary(raw.to_vec(), Some(offset), gbk);
            assert_eq!(text, "茅STALE中");
            assert_eq!(boundary, Some("茅STALE".len()));
        }
        let (text, split) =
            decode_window_with_boundary("éSTALE中".as_bytes().to_vec(), Some(9), gbk);
        assert_eq!(text, "éSTALE中");
        assert_eq!(split, Some("éSTALE".len()));

        let mut wide = vec![0xff, 0xfe];
        wide.extend("中STALE😀".encode_utf16().flat_map(u16::to_le_bytes));
        let (text, split) =
            decode_window_with_boundary(wide.clone(), Some(wide.len() - 2), Disabled);
        assert_eq!(text, "中STALE😀");
        assert_eq!(split, Some("中STALE".len()));
    }

    #[test]
    fn generation_change_does_not_allow_a_post_deadline_snapshot() {
        let shared = Arc::new((Mutex::new(SessionOutputState::default()), Condvar::new()));
        let cursor = {
            let mut state = lock_unpoisoned(&shared.0);
            state.push_bytes(b"READY");
            let cursor = state.end_offset();
            state.push_bytes(b"noise");
            cursor
        };
        let spec = parse_wait_for("(?s).*READY").unwrap();
        let deadline = Instant::now() + Duration::from_millis(20);
        let snapshots = std::cell::Cell::new(0);
        let hook = || {
            snapshots.set(snapshots.get() + 1);
            if snapshots.get() == 1 {
                lock_unpoisoned(&shared.0).push_bytes(b"x");
                thread::sleep(deadline.saturating_duration_since(Instant::now()));
                assert!(Instant::now() >= deadline);
                lock_unpoisoned(&shared.0).push_bytes(b"LATE_READY");
            }
        };
        let outcome = wait_for_session_condition_inner(
            &shared,
            &spec,
            deadline,
            Some(cursor),
            None,
            Some(&hook),
        );
        let (text, _, _, matched) = wait_outcome_tuple(&shared, outcome);
        assert!(text.contains("LATE_READY"));
        assert!(!matched);
        assert_eq!(snapshots.get(), 1);

        // An immediate read still gets one poll of the already-buffered data.
        lock_unpoisoned(&shared.0).push_bytes(b"READY");
        assert!(wait_for_session_condition(&shared, &spec, 0, None, None).3);
    }

    #[test]
    fn write_wait_for_ignores_complete_pre_write_marker_after_new_output() {
        let shared = Arc::new((
            Mutex::new(SessionOutputState {
                buf: VecDeque::new(),
                base_offset: 0,
                exited: false,
                exit_code: None,
                stdout_eof: false,
                stderr_eof: false,
                generation: 0,
                ..Default::default()
            }),
            Condvar::new(),
        ));
        {
            let mut st = lock_unpoisoned(&shared.0);
            st.push_bytes(b"STALE_MARKER\n");
        }
        let start_cursor = lock_unpoisoned(&shared.0).end_offset();
        {
            let mut st = lock_unpoisoned(&shared.0);
            st.push_bytes(b"FRESH_RESPONSE\n");
        }
        let spec = parse_wait_for("STALE_MARKER").unwrap();
        let (out, _, _, matched) =
            wait_for_session_condition(&shared, &spec, 60, Some(start_cursor), None);
        assert!(
            !matched,
            "complete pre-write STALE_MARKER must NOT match after unrelated new output; out={out:?}"
        );
        assert!(out.contains("FRESH_RESPONSE"), "got: {out:?}");

        // 1b. Pre-write marker with NO new output also must NOT match.
        {
            let mut st = lock_unpoisoned(&shared.0);
            st.push_bytes(b"STALE_MARKER\n");
        }
        let cursor_no_new = lock_unpoisoned(&shared.0).end_offset();
        let (_, _, _, matched_no_new) =
            wait_for_session_condition(&shared, &spec, 50, Some(cursor_no_new), None);
        assert!(!matched_no_new, "stale marker with no new output must not match");
    }

    #[test]
    fn write_wait_for_matches_new_marker_after_stale_and_split_chunks_and_overlap() {
        let make_shared = || {
            Arc::new((
                Mutex::new(SessionOutputState {
                    buf: VecDeque::new(),
                    base_offset: 0,
                    exited: false,
                    exit_code: None,
                    stdout_eof: false,
                    stderr_eof: false,
                    generation: 0,
                    ..Default::default()
                }),
                Condvar::new(),
            ))
        };

        // 1. Same window has pre-write STALE_MARKER followed by post-write STALE_MARKER -> MUST match.
        let sh1 = make_shared();
        {
            let mut st = lock_unpoisoned(&sh1.0);
            st.push_bytes(b"STALE_MARKER\n");
        }
        let c1 = lock_unpoisoned(&sh1.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh1.0);
            st.push_bytes(b"NOISE\nSTALE_MARKER\n");
        }
        let spec = parse_wait_for("STALE_MARKER").unwrap();
        let (out1, _, _, m1) = wait_for_session_condition(&sh1, &spec, 200, Some(c1), None);
        assert!(m1, "fresh STALE_MARKER after stale one in same window must match");
        assert!(out1.contains("NOISE\nSTALE_MARKER"), "got: {out1:?}");

        // 2. Post-write token split across two chunks (`STA` then `LE_MARKER\n`) after a stale marker -> MUST match.
        let sh2 = make_shared();
        {
            let mut st = lock_unpoisoned(&sh2.0);
            st.push_bytes(b"STALE_MARKER\n");
        }
        let c2 = lock_unpoisoned(&sh2.0).end_offset();
        let sh2_bg = sh2.clone();
        let writer = thread::spawn(move || {
            let push = |b: &[u8]| {
                let (lock, cvar) = &*sh2_bg;
                let mut g = lock_unpoisoned(lock);
                g.push_bytes(b);
                cvar.notify_all();
            };
            thread::sleep(Duration::from_millis(15));
            push(b"STA");
            thread::sleep(Duration::from_millis(20));
            push(b"LE_MARKER\n");
        });
        let (out2, _, _, m2) = wait_for_session_condition(&sh2, &spec, 1_500, Some(c2), None);
        writer.join().unwrap();
        assert!(m2, "split post-write STA + LE_MARKER must match; out={out2:?}");

        // 3. Overlapping match across start_cursor (`aba` pre-write + `ba` post-write for regex `aba`) -> MUST match.
        let sh3 = make_shared();
        {
            let mut st = lock_unpoisoned(&sh3.0);
            st.push_bytes(b"aba");
        }
        let c3 = lock_unpoisoned(&sh3.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh3.0);
            st.push_bytes(b"ba\n");
        }
        let spec_aba = parse_wait_for("aba").unwrap();
        let (_, _, _, m3) = wait_for_session_condition(&sh3, &spec_aba, 200, Some(c3), None);
        assert!(m3, "overlapping match extending into post-write bytes must match");
    }

    #[test]
    fn write_wait_for_stale_exclusion_handles_ansi_utf8_anchors_ring_eviction_and_read() {
        let make_shared = || {
            Arc::new((
                Mutex::new(SessionOutputState {
                    buf: VecDeque::new(),
                    base_offset: 0,
                    exited: false,
                    exit_code: None,
                    stdout_eof: false,
                    stderr_eof: false,
                    generation: 0,
                    ..Default::default()
                }),
                Condvar::new(),
            ))
        };

        // 1. ANSI-wrapped stale marker + ANSI-wrapped unrelated post-write output -> must NOT match.
        let sh_ansi = make_shared();
        {
            let mut st = lock_unpoisoned(&sh_ansi.0);
            st.push_bytes(b"\x1b[32mSTALE_ANSI\x1b[0m\n");
        }
        let c_ansi = lock_unpoisoned(&sh_ansi.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_ansi.0);
            st.push_bytes(b"\x1b[31mFRESH_ANSI\x1b[0m\n");
        }
        let spec_ansi = parse_wait_for("STALE_ANSI").unwrap();
        let (_, _, _, m_ansi) =
            wait_for_session_condition(&sh_ansi, &spec_ansi, 50, Some(c_ansi), None);
        assert!(!m_ansi, "ANSI-wrapped pre-write marker must not match");

        // 1b. Split ANSI sequence across start_cursor (`OLD\n\x1b[32` pre + `mNEW_HIT\n` post) -> MUST match NEW_HIT, not OLD.
        let sh_split_ansi = make_shared();
        {
            let mut st = lock_unpoisoned(&sh_split_ansi.0);
            st.push_bytes(b"OLD_HIT\n\x1b[32");
        }
        let c_sa = lock_unpoisoned(&sh_split_ansi.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_split_ansi.0);
            st.push_bytes(b"mNEW_HIT\n");
        }
        let (_, _, _, m_old_sa) = wait_for_session_condition(
            &sh_split_ansi,
            &parse_wait_for("OLD_HIT").unwrap(),
            50,
            Some(c_sa),
            None,
        );
        assert!(!m_old_sa, "OLD_HIT before split ANSI must not match");
        {
            let mut st = lock_unpoisoned(&sh_split_ansi.0);
            st.push_bytes(b"OLD_HIT\n\x1b[32");
        }
        let c_sa2 = lock_unpoisoned(&sh_split_ansi.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_split_ansi.0);
            st.push_bytes(b"mNEW_HIT\n");
        }
        let (_, _, _, m_new_sa) = wait_for_session_condition(
            &sh_split_ansi,
            &parse_wait_for("NEW_HIT").unwrap(),
            100,
            Some(c_sa2),
            None,
        );
        assert!(m_new_sa, "NEW_HIT after split ANSI must match");

        // 2. Traditional Chinese UTF-8 pre-write marker vs post-write unrelated text.
        let sh_utf8 = make_shared();
        {
            let mut st = lock_unpoisoned(&sh_utf8.0);
            st.push_bytes("舊繁體標記\n".as_bytes());
        }
        let c_utf8 = lock_unpoisoned(&sh_utf8.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_utf8.0);
            st.push_bytes("新回應內容\n".as_bytes());
        }
        let spec_zh = parse_wait_for("舊繁體標記").unwrap();
        let (_, _, _, m_zh_stale) =
            wait_for_session_condition(&sh_utf8, &spec_zh, 50, Some(c_utf8), None);
        assert!(!m_zh_stale, "stale Traditional Chinese marker must not match");

        // 2b. `read` (`start_cursor = None`) MUST still match pre-existing buffered data.
        {
            let mut st = lock_unpoisoned(&sh_utf8.0);
            st.push_bytes("舊繁體標記\n".as_bytes());
        }
        let (_, _, _, m_zh_read) =
            wait_for_session_condition(&sh_utf8, &spec_zh, 100, None, None);
        assert!(m_zh_read, "read (start_cursor=None) must still match pre-existing buffer");

        // 3. Line-start `^` boundary preserved across start_cursor.
        let sh_anchor = make_shared();
        {
            let mut st = lock_unpoisoned(&sh_anchor.0);
            st.push_bytes(b"PREFIX_");
        }
        let c_anc = lock_unpoisoned(&sh_anchor.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_anchor.0);
            st.push_bytes(b"ANCHORED\n");
        }
        let spec_anc = parse_wait_for("^ANCHORED$").unwrap();
        let (_, _, _, m_mid) =
            wait_for_session_condition(&sh_anchor, &spec_anc, 50, Some(c_anc), None);
        assert!(!m_mid, "^ANCHORED$ must not match when preceded by non-newline pre-write text");

        {
            let mut st = lock_unpoisoned(&sh_anchor.0);
            st.push_bytes(b"OLD_LINE\n");
        }
        let c_anc2 = lock_unpoisoned(&sh_anchor.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_anchor.0);
            st.push_bytes(b"ANCHORED\n");
        }
        let (_, _, _, m_bol) =
            wait_for_session_condition(&sh_anchor, &spec_anc, 100, Some(c_anc2), None);
        assert!(m_bol, "^ANCHORED$ must match when pre-write ended with newline");

        // 4. Ring-buffer eviction advances `base_offset` past `start_cursor` cleanly.
        let sh_ring = make_shared();
        {
            let mut st = lock_unpoisoned(&sh_ring.0);
            st.push_bytes_with_cap(b"STALE_RING\n", 64);
        }
        let c_ring = lock_unpoisoned(&sh_ring.0).end_offset();
        {
            let mut st = lock_unpoisoned(&sh_ring.0);
            st.push_bytes_with_cap(&[b'x'; 80], 64);
            st.push_bytes_with_cap(b"\nRING_FRESH\n", 64);
            assert!(
                st.base_offset > c_ring,
                "expected base_offset ({}) > start_cursor ({c_ring})",
                st.base_offset
            );
        }
        let (_, _, _, m_ring) = wait_for_session_condition(
            &sh_ring,
            &parse_wait_for("RING_FRESH").unwrap(),
            100,
            Some(c_ring),
            None,
        );
        assert!(m_ring, "post-eviction fresh token must match when base_offset > start_cursor");
    }

    #[test]
    fn live_session_write_wait_for_ignores_stale_marker_and_matches_fresh() {
        let mgr = SessionManager::new();
        let started = mgr
            .start_with_root_opts(
                fx::REPL_LIVE_READY,
                None,
                None,
                Some("LIVE_READY"),
                Some(5_000),
            )
            .expect("start cmd");
        let id = started.split_whitespace().nth(1).unwrap().to_string();

        // Write a marker without draining it, then wait until buffered.
        mgr.write(&id, "echo STALE_LIVE_77\r\n").expect("write stale");
        let dl = Instant::now() + Duration::from_secs(3);
        loop {
            let has_marker = {
                let g = lock_unpoisoned(&mgr.sessions);
                let sh = g.get(&id).unwrap().shared.clone();
                drop(g);
                let st = lock_unpoisoned(&sh.0);
                st.snapshot_string().contains("STALE_LIVE_77")
            };
            if has_marker {
                break;
            }
            assert!(Instant::now() < dl, "stale marker never arrived in buffer");
            thread::sleep(Duration::from_millis(10));
        }

        // Write unrelated response while waiting for STALE_LIVE_77 -> must time out!
        let stale_reply = mgr
            .write_opts(
                &id,
                "echo FRESH_OTHER_88\r\n",
                None,
                Some("STALE_LIVE_77"),
                Some(350),
            )
            .expect("write_opts");
        assert!(
            stale_reply.contains("wait_for timed out"),
            "expected wait_for timeout for stale pre-write marker, got:\n{stale_reply}"
        );
        assert!(
            stale_reply.contains("FRESH_OTHER_88"),
            "expected FRESH_OTHER_88 in output:\n{stale_reply}"
        );

        // Now actually produce STALE_LIVE_77 post-write -> must match promptly!
        let fresh_reply = mgr
            .write_opts(
                &id,
                "echo STALE_LIVE_77\r\n",
                None,
                Some("STALE_LIVE_77"),
                Some(3_000),
            )
            .expect("fresh write_opts");
        assert!(
            !fresh_reply.contains("wait_for timed out") && fresh_reply.contains("STALE_LIVE_77"),
            "expected fresh STALE_LIVE_77 match, got:\n{fresh_reply}"
        );

        let _ = mgr.kill(&id);
    }

    #[test]
    fn regex_matches_with_min_pos_bounds_find_at_calls_on_large_pre_write_window() {
        let cap = REGEX_SCAN_OVERLAP_BYTES + 2;

        // 1. 16 KiB pre-write ending in READY + unrelated post-write with `(?s).*READY`
        //    (unguarded search_from=0 and guarded search_from=1).
        let mut hay = "a".repeat(16 * 1024);
        hay.push_str("READY\n");
        let min_pos = hay.len();
        hay.push_str("UNRELATED_POST_WRITE\n");
        let m_dot = match parse_wait_for("(?s).*READY").unwrap() {
            WaitForSpec::Regex(m) => m,
            _ => unreachable!(),
        };
        let mut calls = 0usize;
        let hit = regex_matches_with_min_pos_counted(&m_dot, hay.as_bytes(), 0, Some(min_pos), &mut calls);
        assert!(!hit, "stale READY must not match");
        assert!(
            calls <= cap,
            "unbounded scan on (?s).*READY: {calls} find_at calls (cap {cap})"
        );

        let mut guarded = Vec::with_capacity(hay.len() + 1);
        guarded.push(b'x');
        guarded.extend_from_slice(hay.as_bytes());
        let mut calls_g = 0usize;
        let hit_g = regex_matches_with_min_pos_counted(
            &m_dot,
            &guarded,
            1,
            Some(min_pos + 1),
            &mut calls_g,
        );
        assert!(!hit_g, "guarded stale READY must not match");
        assert!(
            calls_g <= cap,
            "unbounded guarded scan on (?s).*READY: {calls_g} find_at calls (cap {cap})"
        );

        // 2. 16 KiB pre-write spaces + READY with `\s*READY`.
        let mut hay_ws = " ".repeat(16 * 1024);
        hay_ws.push_str("READY\n");
        let min_ws = hay_ws.len();
        hay_ws.push_str("OTHER\n");
        let m_ws = match parse_wait_for(r"\s*READY").unwrap() {
            WaitForSpec::Regex(m) => m,
            _ => unreachable!(),
        };
        let mut calls_ws = 0usize;
        let hit_ws = regex_matches_with_min_pos_counted(
            &m_ws,
            hay_ws.as_bytes(),
            0,
            Some(min_ws),
            &mut calls_ws,
        );
        assert!(!hit_ws, "stale ws+READY must not match");
        assert!(
            calls_ws <= cap,
            "unbounded scan on \\s*READY: {calls_ws} find_at calls (cap {cap})"
        );

        // 3. Multi-byte UTF-8 crossing `min_pos - REGEX_SCAN_OVERLAP_BYTES` aligns safely on char boundary.
        let mut hay_zh = "繁".repeat(3000); // 9000 bytes
        hay_zh.push_str("READY\n");
        let min_zh = hay_zh.len();
        hay_zh.push_str("新資料\n");
        let mut calls_zh = 0usize;
        let hit_zh = regex_matches_with_min_pos_counted(
            &m_dot,
            hay_zh.as_bytes(),
            0,
            Some(min_zh),
            &mut calls_zh,
        );
        assert!(!hit_zh, "stale UTF-8 READY must not match");
        assert!(
            calls_zh <= cap,
            "unbounded UTF-8 scan: {calls_zh} find_at calls (cap {cap})"
        );

        // 4. Absolute worst-case regex `a` matching every byte of 16 KiB pre-write -> still <= cap.
        let mut hay_all_a = "a".repeat(16 * 1024);
        let min_a = hay_all_a.len();
        hay_all_a.push('b');
        let m_a = match parse_wait_for("a").unwrap() {
            WaitForSpec::Regex(m) => m,
            _ => unreachable!(),
        };
        let mut calls_a = 0usize;
        let hit_a = regex_matches_with_min_pos_counted(
            &m_a,
            hay_all_a.as_bytes(),
            0,
            Some(min_a),
            &mut calls_a,
        );
        assert!(!hit_a, "stale 'a' must not match");
        assert!(
            calls_a <= cap,
            "worst-case single-byte regex exceeded cap: {calls_a} > {cap}"
        );

        // 5. Cross-write span >2 KiB with no earlier stale match still succeeds on the very first call.
        let mut hay_span = "BEGIN_".to_string();
        hay_span.push_str(&"z".repeat(2200));
        let min_span = hay_span.len();
        hay_span.push_str("_END");
        let m_span = match parse_wait_for("BEGIN_.*_END").unwrap() {
            WaitForSpec::Regex(m) => m,
            _ => unreachable!(),
        };
        let mut calls_span = 0usize;
        let hit_span = regex_matches_with_min_pos_counted(
            &m_span,
            hay_span.as_bytes(),
            0,
            Some(min_span),
            &mut calls_span,
        );
        assert!(hit_span, "cross-write >2 KiB span without prior stale match must hit");
        assert_eq!(calls_span, 1, "expected 1 find_at call for direct cross-write hit");
    }

    fn expect_regex(pat: &str) -> Arc<RegexMatcher> {
        match parse_wait_for(pat).unwrap_or_else(|e| panic!("{pat}: {e}")) {
            WaitForSpec::Regex(m) => m,
            WaitForSpec::Port(_) => panic!("expected regex for {pat}"),
        }
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    fn session_shared(mgr: &SessionManager, id: &str) -> Arc<(Mutex<SessionOutputState>, Condvar)> {
        lock_unpoisoned(&mgr.sessions).get(id).unwrap().shared.clone()
    }

    fn hold_consumer_turn(shared: &Arc<(Mutex<SessionOutputState>, Condvar)>) -> SessionConsumerGuard {
        match acquire_consumer_turn(shared, Instant::now() + Duration::from_secs(1), None) {
            ConsumerAcquire::Acquired(g) => g,
            _ => panic!("expected immediate consumer acquire on idle session"),
        }
    }

    #[cfg_attr(not(windows), allow(dead_code))]
    fn wait_queue_len(shared: &Arc<(Mutex<SessionOutputState>, Condvar)>, len: usize) {
        let dl = Instant::now() + Duration::from_secs(2);
        while lock_unpoisoned(&shared.0).consumer_queue.len() < len {
            assert!(Instant::now() < dl, "consumer queue never reached {len}");
            thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn wait_for_allows_cr_lf_and_multiline_regexes_while_keeping_crlf_anchors_issue96() {
        // 1. Exact #96 repro (`\r?\n`), strict `\r\n`, literal `\n`, bare `\r`, `\s+`, and `(?s)`.
        let m_opt = expect_regex(r"DONE_STEP\r?\nPS ");
        assert!(m_opt.is_match(b"DONE_STEP\r\nPS ").unwrap());
        assert!(m_opt.is_match(b"DONE_STEP\nPS ").unwrap());
        assert!(!m_opt.is_match(b"DONE_STEP PS ").unwrap());

        let m_crlf = expect_regex(r"DONE_STEP\r\nPS ");
        assert!(m_crlf.is_match(b"DONE_STEP\r\nPS ").unwrap());
        assert!(!m_crlf.is_match(b"DONE_STEP\nPS ").unwrap());

        let m_lf = expect_regex(r"DONE_STEP\nPS ");
        assert!(m_lf.is_match(b"DONE_STEP\nPS ").unwrap());
        assert!(!m_lf.is_match(b"DONE_STEP\r\nPS ").unwrap());

        assert!(expect_regex(r"foo\rbar").is_match(b"foo\rbar").unwrap());
        assert!(expect_regex(r"foo\x{0d}bar").is_match(b"foo\rbar").unwrap());

        let m_ws = expect_regex(r"DONE_STEP\s+PS ");
        assert!(m_ws.is_match(b"DONE_STEP\r\nPS ").unwrap());
        assert!(m_ws.is_match(b"DONE_STEP\nPS ").unwrap());

        assert!(expect_regex(r"(?s)DONE.*PS ").is_match(b"DONE\r\nmid\r\nPS ").unwrap());

        // 2. CRLF-aware `^`/`$` anchors hold and unflagged `.` does not cross `\r`/`\n`.
        let m_anch = expect_regex(r"^ANCHORED$");
        assert!(m_anch.is_match(b"ANCHORED\r\n").unwrap());
        assert!(m_anch.is_match(b"ANCHORED\n").unwrap());
        assert!(m_anch.is_match(b"first\r\nANCHORED\r\nlast").unwrap());
        assert!(!m_anch.is_match(b"xANCHORED\r\n").unwrap());
        assert!(!m_anch.is_match(b"ANCHOREDx\r\n").unwrap());
        assert!(expect_regex(r"^DONE_STEP\r?\nPS >$")
            .is_match(b"banner\r\nDONE_STEP\r\nPS >\r\n")
            .unwrap());
        assert!(!expect_regex(r"^DONE.*PS$").is_match(b"DONE\r\nPS\r\n").unwrap());

        // 3. Invalid regex syntax still fails cleanly (cached path too).
        let bad = match parse_wait_for("[unclosed") {
            Err(e) => e,
            Ok(_) => panic!("expected invalid regex to error"),
        };
        assert!(bad.contains("invalid wait_for regex"), "got: {bad}");

        // 4. Live streaming wait with split CRLF + ANSI chunks.
        let spec_opt = parse_wait_for(r"DONE_STEP\r?\nPS ").unwrap();
        let shared = Arc::new((Mutex::new(SessionOutputState::default()), Condvar::new()));
        let sh_bg = shared.clone();
        let writer = thread::spawn(move || {
            let push = |bytes: &[u8]| {
                let (lock, cvar) = &*sh_bg;
                lock_unpoisoned(lock).push_bytes(bytes);
                cvar.notify_all();
            };
            push(b"DONE_STEP\r");
            thread::sleep(Duration::from_millis(15));
            push(b"\n\x1b[32mPS \x1b[0m");
        });
        let (stream_out, _, _, matched) =
            wait_for_session_condition(&shared, &spec_opt, 2000, None, None);
        writer.join().unwrap();
        assert!(matched, "split CRLF + ANSI chunk must match DONE_STEP\\r?\\nPS ");
        assert!(stream_out.contains("DONE_STEP"), "got: {stream_out:?}");

        // 5. Live SessionManager end-to-end with Windows CRLF command output.
        let mgr = SessionManager::new();
        let out = mgr
            .start_with_root_opts(
                fx::CRLF_STEPS,
                None,
                None,
                Some(r"DONE_STEP\r\nPS_READY"),
                Some(10_000),
            )
            .unwrap();
        assert!(out.contains("DONE_STEP") && out.contains("PS_READY"), "got: {out:?}");
        assert!(!out.contains("wait_for timed out"), "got: {out:?}");
        if let Some(id) = out.split_whitespace().nth(1) {
            let _ = mgr.kill(id);
        }
    }

    /// Pushes `first` (already scanned: the cursor sits at its end), then `second`, marks the
    /// session finished, and runs the real wait from that cursor, so the chunk boundary is
    /// deterministic (no writer-thread timing).
    fn wait_for_across_chunk_boundary(pattern: &str, first: &[u8], second: &[u8]) -> bool {
        let spec = parse_wait_for(pattern).unwrap_or_else(|e| panic!("{pattern}: {e}"));
        let mut st = SessionOutputState::default();
        st.push_bytes(first);
        let cursor = st.end_offset();
        st.push_bytes(second);
        st.exited = true;
        st.stdout_eof = true;
        st.stderr_eof = true;
        let shared = Arc::new((Mutex::new(st), Condvar::new()));
        wait_for_session_condition(&shared, &spec, 1000, Some(cursor), None).3
    }

    #[test]
    fn wait_for_multiline_regex_classification_issue96() {
        let can_cross = |pat: &str| regex_can_match_newline(&expect_regex(pat));
        assert!(!can_cross("READY"));
        assert!(!can_cross(r"Listening on \S+"));
        assert!(!can_cross(r"foo\rbar"));
        assert!(can_cross(r"DONE_STEP\r?\nPS "));
        assert!(can_cross(r"DONE\s+PS"));
        assert!(can_cross(r"(?s)BEGIN.*END"));
        // Conservative: CRLF line anchors are treated as possibly matching `\r`/`\n`.
        assert!(can_cross("^ANCHORED$"));
    }

    #[test]
    fn wait_for_multiline_regex_survives_chunk_boundaries_after_long_lines_issue96() {
        // 1. Match starts on a line longer than the 2 KB single-line overlap; CRLF ends chunk 1.
        let mut first = "a".repeat(3000).into_bytes();
        first.extend_from_slice(b" DONE_STEP\r\n");
        assert!(wait_for_across_chunk_boundary(r"DONE_STEP\r?\nPS ", &first, b"PS "));

        // 2. Pattern begins with the line terminator that ended a long line in chunk 1.
        let mut first = "x".repeat(3000).into_bytes();
        first.extend_from_slice(b"\r\n");
        assert!(wait_for_across_chunk_boundary(r"\r?\nPS ", &first, b"PS C:\\> "));
        assert!(wait_for_across_chunk_boundary(r"\r\nPS ", &first, b"PS C:\\> "));

        // 3. `(?s)` span over 2 KB, split across chunks.
        let mut first = b"BEGIN\r\n".to_vec();
        first.extend_from_slice("z".repeat(2100).as_bytes());
        first.extend_from_slice(b"\r\n");
        assert!(wait_for_across_chunk_boundary(r"(?s)BEGIN.*END", &first, b"END"));

        // 4. The multi-line window start never splits a `\r\n` pair: chunk 1 ends exactly
        //    `REGEX_SCAN_MULTILINE_OVERLAP_BYTES` after the `\n`, with no earlier newline and the
        //    buffer start out of back-alignment reach.
        let mut first = "p".repeat(REGEX_SCAN_OVERLAP_BYTES + 10).into_bytes();
        first.extend_from_slice(b"\r\n");
        first.extend_from_slice("y".repeat(REGEX_SCAN_MULTILINE_OVERLAP_BYTES - 1).as_bytes());
        assert!(wait_for_across_chunk_boundary(r"\r\ny+END", &first, b"END"));
    }

    #[test]
    fn wait_for_multiline_regex_respects_span_cap_and_line_anchor_guard_issue96() {
        // Multi-line windows stay bounded (O(1) per chunk) however much output accumulates.
        let mut st = SessionOutputState::default();
        let line = format!("{}\r\n", "noisy_log_line_0123456789abcdef".repeat(32));
        let mut cursor = 0u64;
        for _ in 0..256 {
            st.push_bytes(line.as_bytes());
            let (win, _, end, _) = st.snapshot_window_from(cursor, true);
            assert!(
                win.len()
                    <= REGEX_SCAN_MULTILINE_OVERLAP_BYTES + REGEX_SCAN_OVERLAP_BYTES + line.len(),
                "multi-line window grew to {} bytes",
                win.len()
            );
            if cursor > (REGEX_SCAN_MULTILINE_OVERLAP_BYTES + REGEX_SCAN_OVERLAP_BYTES) as u64 {
                // Window starts mid-line: widened back to, and keeping, the preceding `\r\n`.
                assert!(win.starts_with("\r\n"), "window should keep the CRLF terminator");
            }
            cursor = end;
        }

        // Span cap: a match starting more than `REGEX_SCAN_MULTILINE_OVERLAP_BYTES` (+ bounded
        // back-alignment) before the newest chunk is out of range by design.
        let mut first = b"BEGIN\r\n".to_vec();
        first.extend_from_slice(
            "z".repeat(REGEX_SCAN_MULTILINE_OVERLAP_BYTES + REGEX_SCAN_OVERLAP_BYTES + 1024)
                .as_bytes(),
        );
        first.extend_from_slice(b"\r\n");
        assert!(!wait_for_across_chunk_boundary(r"(?s)BEGIN.*END", &first, b"END"));
        // Same span inside one chunk still matches (whole new data is always scanned).
        let mut whole = first.clone();
        whole.extend_from_slice(b"END");
        assert!(wait_for_across_chunk_boundary(r"(?s)BEGIN.*END", b"", &whole));

        // Mid-line window start (no newline nearby): `^` must not match at the window start.
        let mut first = b"X".to_vec();
        first.extend_from_slice("w".repeat(20_000).as_bytes());
        assert!(!wait_for_across_chunk_boundary(r"^w+READY", &first, b"READY"));
        let whole_line = [first.as_slice(), b"READY".as_slice()].concat();
        assert!(wait_for_across_chunk_boundary(r"^Xw+READY", b"", &whole_line));
        // ...while a real line start after the window start still anchors.
        assert!(wait_for_across_chunk_boundary(r"^READY$", &first, b"\r\nREADY\r\n"));
    }

    #[test]
    fn wait_for_dollar_anchor_matches_unterminated_prompt_without_newline() {
        let shared = Arc::new((Mutex::new(SessionOutputState::default()), Condvar::new()));
        lock_unpoisoned(&shared.0).push_bytes(b"PS >");
        let spec = parse_wait_for("^PS >$").unwrap();
        let (out, _, _, matched) = wait_for_session_condition(&shared, &spec, 500, None, None);
        assert!(matched, "expected ^PS >$ to match prompt without trailing newline");
        assert_eq!(out, "PS >");
    }

    #[test]
    fn wait_for_cache_reuses_matchers_and_still_rejects_invalid_patterns() {
        let mgr = SessionManager::new();
        let a = mgr.parse_wait_for_cached("READY[0-9]+").unwrap();
        let b = mgr.parse_wait_for_cached("READY[0-9]+").unwrap();
        match (&a, &b) {
            (WaitForSpec::Regex(ma), WaitForSpec::Regex(mb)) => {
                assert!(Arc::ptr_eq(ma, mb), "compiled matcher should be cached");
            }
            _ => panic!("expected regex wait_for spec"),
        }
        assert!(mgr.parse_wait_for_cached("port:0").is_err());
        assert!(matches!(mgr.parse_wait_for_cached("port:8080"), Ok(WaitForSpec::Port(8080))));
        assert!(mgr.parse_wait_for_cached("(unclosed").is_err());
        assert!(mgr.parse_wait_for_cached(r"DONE\r?\nPS ").is_ok(), "#96 patterns via cache");
        // Bounded: never grows past WAIT_FOR_CACHE_MAX; oversized patterns bypass it.
        for i in 0..(WAIT_FOR_CACHE_MAX * 2) {
            mgr.parse_wait_for_cached(&format!("TOKEN_{i}")).unwrap();
        }
        let long = "x".repeat(WAIT_FOR_CACHE_MAX_PATTERN_BYTES + 1);
        mgr.parse_wait_for_cached(&long).unwrap();
        let cache = lock_unpoisoned(&mgr.wait_for_cache);
        assert!(cache.len() <= WAIT_FOR_CACHE_MAX, "cache grew to {}", cache.len());
        assert!(!cache.contains_key(&long));
    }

    #[cfg(windows)]
    #[test]
    fn env_prefixed_command_never_falls_back_to_raw_cmd_issue133() {
        let env = runner::cached_process_env();
        let dir = std::env::temp_dir();
        for cmd in [
            "FASTSH_REPRO=demo node app.js > out.txt 2>&1",
            "FASTSH_REPRO=demo node app.js 2>&1 > out.txt",
            "FOO=1 echo hi > out.txt",
            "  _X1=1 echo a && echo b",
        ] {
            match resolve_session_command(cmd, &dir, &env) {
                Err(e) => assert!(e.contains("KEY=VAL"), "{cmd}: {e}"),
                Ok(_) => panic!("{cmd} must fail closed instead of reaching cmd.exe"),
            }
        }
        // Commands without an env prefix still reach the cmd.exe fallback.
        for cmd in ["cmd /c echo hi > out.txt 2>&1", "echo a=b && echo c"] {
            assert!(resolve_session_command(cmd, &dir, &env).is_ok(), "{cmd}");
        }
        assert!(starts_with_env_assignment("_A=1 x"));
        assert!(!starts_with_env_assignment("1X=2 foo"));
        assert!(!starts_with_env_assignment("node --x=1"));
        assert!(!starts_with_env_assignment("=x"));
    }

    #[test]
    fn concurrent_write_wait_for_and_read_do_not_steal_each_other_output() {
        let mgr = Arc::new(SessionManager::new());
        let started = mgr
            .start_with_root_opts(
                fx::REPL_SESS_READY,
                None,
                None,
                Some("SESS_READY"),
                Some(5_000),
            )
            .expect("start cmd session");
        let id = started.split_whitespace().nth(1).unwrap().to_string();

        for i in 0..12 {
            let tok = format!("CONC_TOK_{i}");
            let barrier = Arc::new(std::sync::Barrier::new(2));
            let (m_w, id_w, tok_w, b_w) = (mgr.clone(), id.clone(), tok.clone(), barrier.clone());
            let t_w = thread::spawn(move || {
                b_w.wait();
                m_w.write_opts(&id_w, &format!("echo {tok_w}\r\n"), None, Some(&tok_w), Some(2_000))
            });
            let (m_r, id_r, b_r) = (mgr.clone(), id.clone(), barrier.clone());
            let t_r = thread::spawn(move || {
                b_r.wait();
                m_r.read_opts(&id_r, Some(30), None, None)
            });
            let w_res = t_w.join().unwrap().expect("write should succeed");
            let _ = t_r.join().unwrap().expect("read should succeed");
            assert!(
                !w_res.contains("wait_for timed out") && w_res.contains(&tok),
                "iter {i}: concurrent read stole {tok}:\n{w_res}"
            );
        }

        // Two concurrent write(wait_for) calls each receive their own token.
        for i in 0..4 {
            let (tok_a, tok_b) = (format!("PAR_A_{i}"), format!("PAR_B_{i}"));
            let barrier = Arc::new(std::sync::Barrier::new(2));
            let (ma, ia, ta, ba) = (mgr.clone(), id.clone(), tok_a.clone(), barrier.clone());
            let th_a = thread::spawn(move || {
                ba.wait();
                ma.write_opts(&ia, &format!("echo {ta}\r\n"), None, Some(&ta), Some(3_000))
            });
            let (mb, ib, tb, bb) = (mgr.clone(), id.clone(), tok_b.clone(), barrier.clone());
            let th_b = thread::spawn(move || {
                bb.wait();
                mb.write_opts(&ib, &format!("echo {tb}\r\n"), None, Some(&tb), Some(3_000))
            });
            let ra = th_a.join().unwrap().expect("write A should succeed");
            let rb = th_b.join().unwrap().expect("write B should succeed");
            assert!(!ra.contains("wait_for timed out") && ra.contains(&tok_a), "A:\n{ra}");
            assert!(!rb.contains("wait_for timed out") && rb.contains(&tok_b), "B:\n{rb}");
        }

        // Zero-wait poll while another consumer holds the turn: consumes nothing, says busy.
        let shared = session_shared(&mgr, &id);
        let held = hold_consumer_turn(&shared);
        lock_unpoisoned(&shared.0).push_bytes(b"PROTECTED_FOR_HOLDER\n");
        let poll_out = mgr.read_opts(&id, Some(0), None, None).expect("zero-wait read");
        assert!(!poll_out.contains("PROTECTED_FOR_HOLDER"), "poll stole output: {poll_out}");
        assert!(poll_out.contains("busy"), "poll must explain it was busy: {poll_out}");
        // Busy explicit `write(wait_ms=0)` fails without sending input.
        let err_zero_busy = mgr
            .write_opts(&id, "echo ZERO_BUSY\r\n", Some(0), None, None)
            .expect_err("busy wait_ms=0 write must fail");
        assert!(
            err_zero_busy.contains("busy")
                && err_zero_busy.contains("input not sent")
                && err_zero_busy.contains("omit wait_for/wait_ms/timeout_ms"),
            "unexpected busy zero-wait error: {err_zero_busy}"
        );
        drop(held);
        let after = mgr.read_opts(&id, Some(0), None, None).expect("read after release");
        assert!(after.contains("PROTECTED_FOR_HOLDER"), "buffer must stay intact: {after}");
        let idle_zero = mgr
            .write_opts(&id, "echo ZERO_OK\r\n", Some(0), None, None)
            .expect("explicit wait_ms=0 write on idle session should succeed");
        assert!(idle_zero.contains("session"), "got: {idle_zero}");
        let tail = mgr
            .write_opts(&id, "echo AFTER_ZERO\r\n", None, Some("AFTER_ZERO"), Some(3_000))
            .expect("after zero-wait checks");
        assert!(!tail.contains("ZERO_BUSY"), "busy write leaked stdin:\n{tail}");

        let _ = mgr.kill(&id);
    }

    #[test]
    fn fire_and_forget_write_wakes_blocked_read_and_start_output_is_not_stolen() {
        let mgr = Arc::new(SessionManager::new());
        let s1 = mgr
            .start_with_root_opts(fx::REPL_S1_READY, None, None, Some("S1_READY"), Some(5_000))
            .expect("start s1");
        let id1 = s1.split_whitespace().nth(1).unwrap().to_string();
        let s2 = mgr
            .start_with_root_opts(fx::REPL_S2_READY, None, None, Some("S2_READY"), Some(5_000))
            .expect("start s2");
        let id2 = s2.split_whitespace().nth(1).unwrap().to_string();
        let shared1 = session_shared(&mgr, &id1);

        let (m_read, id1_r) = (mgr.clone(), id1.clone());
        let reader =
            thread::spawn(move || m_read.read_opts(&id1_r, None, Some("WAKE_ME_UP"), Some(5_000)));
        wait_queue_len(&shared1, 1);

        // Another session stays fully parallel while s1 is blocked.
        let s2_out = mgr
            .write_opts(&id2, "echo OTHER_OK\r\n", None, Some("OTHER_OK"), Some(2_000))
            .expect("s2 write must not block behind s1");
        assert!(s2_out.contains("OTHER_OK") && !s2_out.contains("wait_for timed out"));

        // Fire-and-forget write bypasses the FIFO and wakes the s1 reader.
        let ff_out = mgr.write(&id1, "echo WAKE_ME_UP\r\n").expect("fire-and-forget write");
        assert!(ff_out.contains("wrote"), "got: {ff_out}");
        let read_out = reader.join().unwrap().expect("reader should finish");
        assert!(
            read_out.contains("WAKE_ME_UP") && !read_out.contains("wait_for timed out"),
            "reader was not woken by fire-and-forget write:\n{read_out}"
        );

        // Initial `start` output must not be stolen by a racing `read` after registration.
        let mgr_start = mgr.clone();
        let t_start = thread::spawn(move || {
            mgr_start.start_with_root_opts(
                fx::START_BANNER,
                None,
                None,
                Some("START_BANNER_77"),
                Some(5_000),
            )
        });
        let probe_dl = Instant::now() + Duration::from_secs(2);
        while Instant::now() < probe_dl {
            let third = lock_unpoisoned(&mgr.sessions)
                .keys()
                .find(|k| *k != &id1 && *k != &id2)
                .cloned();
            if let Some(id3) = third {
                let _ = mgr.read_opts(&id3, Some(0), None, None);
                break;
            }
            thread::sleep(Duration::from_millis(2));
        }
        let s3_out = t_start.join().unwrap().expect("start s3");
        assert!(
            s3_out.contains("START_BANNER_77") && !s3_out.contains("wait_for timed out"),
            "start initial output was stolen:\n{s3_out}"
        );
        let id3 = s3_out.split_whitespace().nth(1).unwrap().to_string();
        let _ = mgr.kill(&id1);
        let _ = mgr.kill(&id2);
        let _ = mgr.kill(&id3);
    }

    #[test]
    fn queued_read_reports_busy_and_gets_full_wait_budget_after_admission() {
        let mgr = Arc::new(SessionManager::new());
        let started = mgr
            .start_with_root_opts(fx::REPL_ADM_READY, None, None, Some("ADM_READY"), Some(5_000))
            .expect("start cmd");
        let id = started.split_whitespace().nth(1).unwrap().to_string();
        let shared = session_shared(&mgr, &id);

        // (c) A read(wait_for) that never gets the turn is "busy", not "wait_for timed out".
        let holder = hold_consumer_turn(&shared);
        let err = mgr
            .read_opts(&id, None, Some("ANYTHING"), Some(80))
            .expect_err("queued read(wait_for) must report busy");
        assert!(
            err.contains("busy") && !err.contains("wait_for timed out"),
            "unexpected queued read error: {err}"
        );

        // (b) Time spent queued must not eat the wait: admitted at ~300ms of a 400ms budget,
        // the token arriving at ~550ms (past t0+400ms) must still match.
        let t0 = Instant::now();
        let (m, i) = (mgr.clone(), id.clone());
        let reader =
            thread::spawn(move || m.read_opts(&i, None, Some("LATE_ADMISSION_TOKEN"), Some(400)));
        wait_queue_len(&shared, 2);
        thread::sleep(Duration::from_millis(300).saturating_sub(t0.elapsed()));
        drop(holder);
        thread::sleep(Duration::from_millis(550).saturating_sub(t0.elapsed()));
        {
            let (lock, cvar) = &*shared;
            lock_unpoisoned(lock).push_bytes(b"LATE_ADMISSION_TOKEN\n");
            cvar.notify_all();
        }
        let out = reader.join().unwrap().expect("admitted read must succeed");
        assert!(
            out.contains("LATE_ADMISSION_TOKEN") && !out.contains("wait_for timed out"),
            "queue wait ate the post-admission budget:\n{out}"
        );
        assert!(lock_unpoisoned(&shared.0).consumer_queue.is_empty());
        let _ = mgr.kill(&id);
    }

    #[test]
    fn stdin_contention_respects_deadline_zero_wait_and_cancellation_without_delivery() {
        use std::sync::mpsc::channel;

        let mgr = Arc::new(SessionManager::new());
        let started = mgr
            .start_with_root_opts(fx::REPL_INPUT_READY, None, None, Some("INPUT_READY"), Some(5_000))
            .unwrap();
        let id = started.split_whitespace().nth(1).unwrap().to_owned();
        let (stdin, shared) = {
            let sessions = lock_unpoisoned(&mgr.sessions);
            let session = &sessions[&id];
            (session.stdin_write.clone(), session.shared.clone())
        };
        let bound = Duration::from_secs(2);
        let held = lock_unpoisoned(&stdin);
        for (wait_ms, pattern, should_cancel) in [
            (Some(0), None, false),
            (Some(80), None, false),
            (None, Some("NEVER"), true),
            (None, None, true),
        ] {
            let (blocked, waiting) = channel();
            lock_unpoisoned(&shared.0).on_stdin_blocked = Some(blocked);
            let cancel = Arc::new(AtomicBool::new(false));
            let (tx, rx) = channel();
            let worker = {
                let (mgr, id, flag) = (mgr.clone(), id.clone(), cancel.clone());
                thread::spawn(move || {
                    let result = mgr.write_opts_cancel(
                        &id,
                        "echo FORBIDDEN_INPUT\r\n",
                        wait_ms,
                        pattern,
                        None,
                        Some(&flag),
                    );
                    tx.send(result).unwrap();
                })
            };
            if wait_ms != Some(0) {
                waiting.recv_timeout(bound).expect("writer did not reach stdin");
                if should_cancel {
                    // Ticketed writers hold the output turn while contending for stdin.
                    assert_eq!(
                        lock_unpoisoned(&shared.0).consumer_queue.is_empty(),
                        pattern.is_none()
                    );
                    cancel.store(true, Ordering::Release);
                }
            }
            let err = rx.recv_timeout(bound).expect("writer stuck on stdin").unwrap_err();
            worker.join().unwrap();
            if should_cancel {
                assert!(err.contains("cancelled"), "{err}");
            } else {
                assert!(err.contains("busy") && err.contains("input not sent"), "{err}");
            }
            assert!(lock_unpoisoned(&shared.0).consumer_queue.is_empty());
        }
        drop(held);
        lock_unpoisoned(&shared.0).on_stdin_blocked = None;

        // The zero-budget path still sends when both locks are free.
        let immediate = mgr.write_opts(&id, "echo IMMEDIATE_OK\r\n", Some(0), None, None).unwrap();
        let tail = mgr
            .write_opts(&id, "echo END_OK\r\n", None, Some("END_OK"), Some(2_000))
            .unwrap();
        let output = immediate + &tail;
        assert!(output.contains("IMMEDIATE_OK") && output.contains("END_OK"), "{output}");
        assert!(!output.contains("FORBIDDEN_INPUT"), "{output}");
        mgr.kill(&id).unwrap();
    }

    #[test]
    fn stdin_cursor_includes_output_arriving_during_contention() {
        let mgr = SessionManager::new();
        let started = mgr
            .start_with_root_opts(fx::REPL_CURSOR_READY, None, None, Some("CURSOR_READY"), Some(5_000))
            .unwrap();
        let id = started.split_whitespace().nth(1).unwrap().to_owned();
        let (stdin, shared) = {
            let sessions = lock_unpoisoned(&mgr.sessions);
            let session = &sessions[&id];
            (session.stdin_write.clone(), session.shared.clone())
        };
        let held = lock_unpoisoned(&stdin);
        let (blocked, waiting) = std::sync::mpsc::channel();
        lock_unpoisoned(&shared.0).on_stdin_blocked = Some(blocked);
        let worker = {
            let (id, stdin, shared) = (id.clone(), stdin.clone(), shared.clone());
            thread::spawn(move || {
                let deadline = Instant::now() + Duration::from_secs(3);
                write_session_input(
                    &id,
                    "echo AFTER_LOCK\r\n",
                    &stdin,
                    &shared,
                    Some((deadline, 3_000)),
                    None,
                )
            })
        };
        waiting.recv_timeout(Duration::from_secs(2)).unwrap();
        let (before_push, boundary) = {
            let mut state = lock_unpoisoned(&shared.0);
            let before = state.end_offset();
            state.push_bytes(b"BEFORE_LOCK\n");
            (before, state.end_offset())
        };
        drop(held);
        let cursor = worker.join().unwrap().unwrap();
        // `cmd.exe`'s asynchronous prompt can also arrive right after `BEFORE_LOCK\n`;
        // what matters is that the cursor was captured after contention, not before it.
        assert!(
            cursor >= boundary && boundary > before_push,
            "cursor={cursor} boundary={boundary} before_push={before_push}"
        );
        lock_unpoisoned(&shared.0).on_stdin_blocked = None;
        let text = mgr.read_opts(&id, None, Some("AFTER_LOCK"), Some(2_000)).unwrap();
        assert!(text.contains("BEFORE_LOCK") && text.contains("AFTER_LOCK"), "{text}");
        mgr.kill(&id).unwrap();
    }

    #[test]
    fn queued_write_timeout_and_cancel_do_not_send_stdin_and_holder_cancel_preserves_buffer() {
        let mgr = Arc::new(SessionManager::new());
        let started = mgr
            .start_with_root_opts(fx::REPL_Q_READY, None, None, Some("Q_READY"), Some(5_000))
            .expect("start cmd");
        let id = started.split_whitespace().nth(1).unwrap().to_string();
        let shared = session_shared(&mgr, &id);
        let holder = hold_consumer_turn(&shared);

        // 1. A queued write that times out returns busy and NEVER writes stdin.
        let err_to = mgr
            .write_opts(&id, "echo NEVER_TIMEOUT_INPUT\r\n", None, Some("NEVER_TIMEOUT_INPUT"), Some(80))
            .expect_err("queued write must time out");
        assert!(err_to.contains("busy") && err_to.contains("input not sent"), "{err_to}");

        // 2. A cancelled queued write never writes stdin, and the next queued write advances.
        let cancel_q = Arc::new(AtomicBool::new(false));
        let (m_c, id_c, c_flag) = (mgr.clone(), id.clone(), cancel_q.clone());
        let th_cancel = thread::spawn(move || {
            m_c.write_opts_cancel(
                &id_c,
                "echo NEVER_CANCEL_INPUT\r\n",
                None,
                Some("NEVER_CANCEL_INPUT"),
                Some(5_000),
                Some(&c_flag),
            )
        });
        wait_queue_len(&shared, 2);
        let (m_next, id_next) = (mgr.clone(), id.clone());
        let th_next = thread::spawn(move || {
            m_next.write_opts(&id_next, "echo NEXT_OK_99\r\n", None, Some("NEXT_OK_99"), Some(4_000))
        });
        wait_queue_len(&shared, 3);
        cancel_q.store(true, Ordering::Relaxed);
        let err_cancel = th_cancel.join().unwrap().expect_err("cancelled queued write must error");
        assert!(err_cancel.contains("cancelled"), "got: {err_cancel}");
        drop(holder);
        let next_out = th_next.join().unwrap().expect("next queued write must advance");
        assert!(
            next_out.contains("NEXT_OK_99") && !next_out.contains("wait_for timed out"),
            "next write failed: {next_out}"
        );
        assert!(
            !next_out.contains("NEVER_TIMEOUT_INPUT") && !next_out.contains("NEVER_CANCEL_INPUT"),
            "timed-out or cancelled write leaked stdin:\n{next_out}"
        );

        // 3. A consumer cancelled before matching leaves buffered output for the next one.
        lock_unpoisoned(&shared.0).push_bytes(b"KEEP_AFTER_CANCEL\n");
        let cancel_holder = Arc::new(AtomicBool::new(false));
        let ch_bg = cancel_holder.clone();
        let bg = thread::spawn(move || {
            thread::sleep(Duration::from_millis(30));
            ch_bg.store(true, Ordering::Relaxed);
        });
        let res_cancelled = mgr.read_opts_cancel(
            &id,
            None,
            Some("WILL_NOT_APPEAR_XYZ"),
            Some(5_000),
            Some(&cancel_holder),
        );
        bg.join().unwrap();
        assert!(res_cancelled.is_err(), "expected cancelled read error");
        let after_cancel = mgr.read_opts(&id, Some(0), None, None).expect("read after cancel");
        assert!(after_cancel.contains("KEEP_AFTER_CANCEL"), "cancel drained buffer:\n{after_cancel}");
        let _ = mgr.kill(&id);
    }

    #[test]
    fn kill_during_regex_snapshot_gap_avoids_deadlock_fake_hit_and_duplicate_tail() {
        let mgr = Arc::new(SessionManager::new());
        let started = mgr
            .start_with_root_opts(fx::REPL_KR_READY, None, None, Some("KR_READY"), Some(5_000))
            .expect("start cmd");
        let id = started.split_whitespace().nth(1).unwrap().to_string();
        let shared = session_shared(&mgr, &id);

        let _ = mgr.read_opts(&id, Some(20), None, None);
        {
            let (lock, cvar) = &*shared;
            lock_unpoisoned(lock).push_bytes(b"FINAL_TAIL_TOKEN\n");
            cvar.notify_all();
        }

        let (tx_in_hook, rx_in_hook) = std::sync::mpsc::channel();
        let (tx_resume, rx_resume) = std::sync::mpsc::channel::<()>();
        let shared_a = shared.clone();
        let th_a = thread::spawn(move || {
            let spec = parse_wait_for("FINAL_TAIL_TOKEN").unwrap();
            let dl = Instant::now() + Duration::from_secs(5);
            let _guard = match acquire_consumer_turn(&shared_a, dl, None) {
                ConsumerAcquire::Acquired(g) => g,
                _ => panic!("thread A should acquire turn"),
            };
            let hook = || {
                let _ = tx_in_hook.send(());
                let _ = rx_resume.recv_timeout(Duration::from_secs(3));
            };
            wait_for_session_condition_inner(&shared_a, &spec, dl, None, None, Some(&hook))
        });
        rx_in_hook
            .recv_timeout(Duration::from_secs(2))
            .expect("thread A should enter post-snapshot window");

        let (m_b, id_b) = (mgr.clone(), id.clone());
        let th_b = thread::spawn(move || {
            m_b.write_opts(&id_b, "echo SHOULD_NOT_RUN\r\n", None, Some("SHOULD_NOT_RUN"), Some(5_000))
        });
        wait_queue_len(&shared, 2);

        // Kill while A is in the unlocked regex gap and B is queued.
        let t0 = Instant::now();
        let kill_out = mgr.kill(&id).expect("kill must succeed without deadlock");
        let _ = tx_resume.send(());
        let outcome_a = th_a.join().unwrap();
        let res_b = th_b.join().unwrap();
        assert!(t0.elapsed() < Duration::from_secs(3), "kill race took too long");
        assert!(
            matches!(outcome_a, WaitOutcome::Closed(CloseReason::Killed)),
            "thread A must report Closed(Killed) rather than a duplicate hit"
        );
        let err_b = res_b.expect_err("queued thread B must abort on kill");
        assert!(err_b.contains("killed"), "unexpected thread B error: {err_b}");
        assert_eq!(
            kill_out.matches("FINAL_TAIL_TOKEN").count(),
            1,
            "kill must receive the final tail exactly once:\n{kill_out}"
        );
    }

    #[test]
    fn reap_lets_active_consumer_finish_final_output_but_kill_aborts_it() {
        for reason in [CloseReason::Reaped, CloseReason::Killed] {
            let shared = Arc::new((Mutex::new(SessionOutputState::default()), Condvar::new()));
            {
                let mut st = lock_unpoisoned(&shared.0);
                st.push_bytes(b"FINAL_OUTPUT\n");
                st.exited = true;
                st.exit_code = Some(0);
            }
            let consumer = hold_consumer_turn(&shared);
            let sh = shared.clone();
            let waiter = thread::spawn(move || {
                let spec = parse_wait_for("NEVER_APPEARS").unwrap();
                let dl = Instant::now() + Duration::from_secs(5);
                wait_for_session_condition_deadline(&sh, &spec, dl, None, None)
            });
            thread::sleep(Duration::from_millis(30));
            // What `shutdown_session` does: mark first, then the pump reports EOF.
            mark_session_closing(&shared, reason);
            {
                let (lock, cvar) = &*shared;
                let mut st = lock_unpoisoned(lock);
                st.stdout_eof = true;
                st.stderr_eof = true;
                st.generation = st.generation.wrapping_add(1);
                cvar.notify_all();
            }
            let outcome = waiter.join().unwrap();
            drop(consumer);
            match (reason, outcome) {
                (
                    CloseReason::Reaped,
                    WaitOutcome::Done {
                        text,
                        exited,
                        exit_code,
                        matched,
                    },
                ) => {
                    assert!(text.contains("FINAL_OUTPUT"), "reap dropped final output: {text:?}");
                    assert!(exited && exit_code == Some(0) && !matched);
                }
                (CloseReason::Killed, WaitOutcome::Closed(CloseReason::Killed)) => {
                    let st = lock_unpoisoned(&shared.0);
                    assert!(!st.buf.is_empty(), "killed consumer must leave the tail for kill");
                }
                (r, _) => panic!("unexpected outcome for {r:?}"),
            }
        }
    }

    #[test]
    fn capacity_reap_lets_queued_consumer_drain_final_output() {
        let mgr = Arc::new(SessionManager::with_max_sessions(1));
        let s1 = mgr
            .start_with_root_opts(
                fx::REAP_FINAL,
                None,
                None,
                None,
                Some(0),
            )
            .expect("start s1");
        assert!(!s1.contains("REAP_FINAL_77"), "output arrived before ping delay: {s1}");
        let id1 = s1.split_whitespace().nth(1).unwrap().to_string();
        let shared1 = session_shared(&mgr, &id1);
        let dl = Instant::now() + Duration::from_secs(5);
        while !lock_unpoisoned(&shared1.0).is_fully_finished() {
            assert!(Instant::now() < dl, "s1 never exited");
            thread::sleep(Duration::from_millis(10));
        }

        // Hold s1's turn and queue a read, then start s2 so capacity reaping removes s1.
        let holder = hold_consumer_turn(&shared1);
        let (m_r, id1_r) = (mgr.clone(), id1.clone());
        let th_r = thread::spawn(move || m_r.read_opts(&id1_r, Some(5_000), None, None));
        wait_queue_len(&shared1, 2);
        let s2 = mgr
            .start_with_root_opts(fx::EXIT0, None, None, None, Some(50))
            .expect("start s2 should reap exited s1");
        assert_eq!(lock_unpoisoned(&shared1.0).close_reason, CloseReason::Reaped);
        drop(holder);

        let out = th_r.join().unwrap().expect("reaped session read must still drain");
        assert!(out.contains("REAP_FINAL_77"), "reap dropped final output:\n{out}");
        assert!(out.contains("exited 0"), "expected exited status:\n{out}");
        // The reaped session is gone; input to it is refused.
        assert!(mgr.write(&id1, "echo x\r\n").is_err());
        if let Some(id2) = s2.split_whitespace().nth(1) {
            let _ = mgr.kill(id2);
        }
    }
}

#[cfg(all(test, unix))]
mod unix_tests {
    use super::*;

    fn session_id(out: &str) -> String {
        out.split_whitespace().nth(1).expect("session id").to_string()
    }

    #[test]
    fn sh_session_wait_for_banner_then_kill() {
        let mgr = SessionManager::new();
        let out = mgr
            .start_with_root_opts(
                "sh -c 'echo BEFORE_TOKEN; sleep 5'",
                None,
                None,
                Some("BEFORE_TOKEN"),
                Some(3000),
            )
            .unwrap();
        assert!(out.contains("BEFORE_TOKEN"), "{out}");
        assert!(!out.contains("wait_for timed out"), "{out}");
        assert!(mgr.kill(&session_id(&out)).unwrap().contains("killed"));
    }

    #[test]
    fn cat_session_echoes_written_stdin() {
        let mgr = SessionManager::new();
        let id = session_id(&mgr.start_with_root_opts("cat", None, None, None, Some(200)).unwrap());
        let out = mgr.write_opts(&id, "hi_from_stdin\n", None, Some("hi_from_stdin"), Some(3000)).unwrap();
        assert!(out.contains("hi_from_stdin"), "{out}");
        assert!(mgr.kill(&id).unwrap().contains("killed"));
    }

    #[test]
    fn env_keys_are_exact_and_env_prefix_with_redirect_runs_under_sh() {
        let mut env: HashMap<OsString, OsString> = HashMap::new();
        env.insert(OsString::from("Path"), OsString::from("/x"));
        assert!(!env_key_matches(&OsString::from("Path"), "PATH"));
        assert_eq!(get_env_case_insensitive(&env, "PATH"), None);
        set_env_case_insensitive(&mut env, "PATH", "/y");
        assert_eq!(get_env_case_insensitive(&env, "Path").as_deref(), Some("/x"));
        assert_eq!(get_env_case_insensitive(&env, "PATH").as_deref(), Some("/y"));

        let dir = std::env::temp_dir().join(format!("fastsh_session_unix_env_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let launch = resolve_session_command(
            "FASTSH_REPRO=demo sh -c 'echo $FASTSH_REPRO' > out.txt 2>&1",
            &dir,
            &runner::cached_process_env(),
        )
        .unwrap();
        assert!(matches!(launch, SessionLaunch::CmdRaw(_)));

        let mgr = SessionManager::new();
        let out = mgr
            .start_with_root_opts(
                "FASTSH_REPRO=demo sh -c 'echo $FASTSH_REPRO' > out.txt 2>&1",
                Some(&dir.to_string_lossy()),
                None,
                None,
                Some(3000),
            )
            .unwrap();
        assert!(out.contains("exited 0"), "{out}");
        assert_eq!(std::fs::read_to_string(dir.join("out.txt")).unwrap(), "demo\n");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
