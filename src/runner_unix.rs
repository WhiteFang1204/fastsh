//! Unix process runner: a process group stands in for the Windows Job Object.
//!
//! Each child gets its own group (`process_group(0)`). The group leader is never reaped
//! before its `JobHandle` drops: the waiter thread only observes the exit (`WNOWAIT`), so the
//! zombie keeps the pid, and with it the group id, reserved for every later signal.
//! The end rules of `ManagedChild::drive` are the state table in AGENTS.md ("Unix runner").

use std::collections::HashMap;
use std::ffi::{OsStr, OsString};
use std::io::Read;
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::{sync_channel, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

pub(crate) use crate::runner_common::*;

/// Longest the driver sleeps before it re-checks `abort_flag` and the deadline.
const TICK: Duration = Duration::from_millis(10);
/// After the primary exits, leftovers in its group are killed after this delay.
const HELPER_REAP_DELAY: Duration = Duration::from_millis(10);
/// A pipe held open by a process outside the group is cut this long after the helper reap.
const ORPHAN_PIPE_GRACE: Duration = Duration::from_millis(150);
/// On timeout or abort, already-written output is drained for at most this long.
const TIMEOUT_DRAIN: Duration = Duration::from_millis(50);
/// Reader threads and blocked stdin writers wake this often to check their stop flags.
const POLL_MS: libc::c_int = 50;
const READ_CHUNK: usize = 64 * 1024;
/// Queued output chunks per child; a full queue blocks the readers (backpressure on the child).
const QUEUE_CHUNKS: usize = 16;

/// A stdin write end (`fd` set) or an event (`fd` empty).
///
/// Events need no fd on unix: every caller stores its `abort_flag` before it signals, and
/// `drive` checks that flag every `TICK`.
pub struct OwnedHandle {
    fd: Option<OwnedFd>,
    retired: Option<Arc<AtomicBool>>,
}

pub fn create_manual_reset_event() -> Result<OwnedHandle, String> {
    Ok(OwnedHandle {
        fd: None,
        retired: None,
    })
}

pub fn signal_event(_event: &OwnedHandle) {}

/// The process group of one child, killed when the last owner drops it.
pub struct JobHandle {
    pid: libc::pid_t,
    retired: Arc<AtomicBool>,
    /// Set once the leader is reaped; no signal is sent after that (its pid may be reused).
    reaped: Mutex<bool>,
}

impl JobHandle {
    /// SIGKILL to the group and to the leader itself (it may have moved to another group).
    /// Returns true when the group signal reached at least one live member.
    fn kill_all(&self) -> bool {
        let reaped = self.reaped.lock().unwrap_or_else(|e| e.into_inner());
        if *reaped {
            return false;
        }
        // SAFETY: plain signal syscalls; the leader is unreaped, so `pid` cannot name another process.
        let hit = unsafe { libc::killpg(self.pid, libc::SIGKILL) } == 0;
        unsafe {
            libc::kill(self.pid, libc::SIGKILL);
        }
        hit
    }
}

impl Drop for JobHandle {
    fn drop(&mut self) {
        self.retired.store(true, Ordering::Release);
        self.kill_all();
        let mut reaped = self.reaped.lock().unwrap_or_else(|e| e.into_inner());
        *reaped = true;
        // SAFETY: reaping our own child; a null status pointer is allowed.
        let r = unsafe { libc::waitpid(self.pid, std::ptr::null_mut(), libc::WNOHANG) };
        if r == 0 {
            // Killed but not yet reapable: reap off the request path.
            let pid = self.pid;
            thread::spawn(move || unsafe {
                libc::waitpid(pid, std::ptr::null_mut(), 0);
            });
        }
    }
}

pub fn terminate_job(job: &JobHandle, _exit_code: u32) {
    job.retired.store(true, Ordering::Release);
    job.kill_all();
}

enum Event {
    Data(bool, Vec<u8>),
    Eof(bool),
    Exit(i32),
}

/// Per-child counters the tests read (live reader threads, queued output bytes).
#[derive(Default)]
pub(crate) struct ChildStats {
    live_readers: AtomicUsize,
    queued_bytes: AtomicUsize,
    max_queued_bytes: AtomicUsize,
}

pub(crate) struct ManagedChild {
    pid: libc::pid_t,
    job: Arc<JobHandle>,
    stdin_write: Option<OwnedHandle>,
    stdout: Option<OwnedFd>,
    stderr: Option<OwnedFd>,
    stats: Arc<ChildStats>,
}

fn set_nonblocking(fd: &OwnedFd) {
    // SAFETY: fcntl on an fd we own.
    unsafe {
        let flags = libc::fcntl(fd.as_raw_fd(), libc::F_GETFL);
        if flags >= 0 {
            libc::fcntl(fd.as_raw_fd(), libc::F_SETFL, flags | libc::O_NONBLOCK);
        }
    }
}

fn poll_fd(fd: libc::c_int, events: libc::c_short, timeout_ms: libc::c_int) -> libc::c_int {
    let mut pfd = libc::pollfd {
        fd,
        events,
        revents: 0,
    };
    // SAFETY: one valid pollfd.
    unsafe { libc::poll(&mut pfd, 1, timeout_ms) }
}

impl ManagedChild {
    pub(crate) fn spawn(
        program: &Path,
        args: &[OsString],
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
    ) -> Result<Self, String> {
        let mut cmd = Command::new(program);
        cmd.args(args);
        Self::spawn_command(cmd, cwd, env, &program.to_string_lossy())
    }

    /// Runs `command` through `/bin/sh -c`, the unix counterpart of the raw `cmd.exe` fallback.
    pub(crate) fn spawn_cmd_raw(
        command: &str,
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
    ) -> Result<Self, String> {
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c").arg(command);
        Self::spawn_command(cmd, cwd, env, "/bin/sh")
    }

    fn spawn_command(
        mut cmd: Command,
        cwd: &Path,
        env: &HashMap<OsString, OsString>,
        label: &str,
    ) -> Result<Self, String> {
        cmd.current_dir(cwd)
            .env_clear()
            .envs(env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .process_group(0);
        let mut child = cmd.spawn().map_err(|e| format!("{label}: failed to start: {e}"))?;
        let pid = child.id() as libc::pid_t;
        let stdin: OwnedFd = child.stdin.take().expect("piped stdin").into();
        let stdout: OwnedFd = child.stdout.take().expect("piped stdout").into();
        let stderr: OwnedFd = child.stderr.take().expect("piped stderr").into();
        // Dropping `Child` neither kills nor reaps; `JobHandle` owns both from here on.
        drop(child);
        for fd in [&stdin, &stdout, &stderr] {
            set_nonblocking(fd);
        }
        let retired = Arc::new(AtomicBool::new(false));
        Ok(Self {
            pid,
            job: Arc::new(JobHandle {
                pid,
                retired: Arc::clone(&retired),
                reaped: Mutex::new(false),
            }),
            stdin_write: Some(OwnedHandle {
                fd: Some(stdin),
                retired: Some(retired),
            }),
            stdout: Some(stdout),
            stderr: Some(stderr),
            stats: Arc::default(),
        })
    }

    pub(crate) fn pid(&self) -> u32 {
        self.pid as u32
    }

    pub(crate) fn job(&self) -> &Arc<JobHandle> {
        &self.job
    }

    pub(crate) fn take_stdin_write(&mut self) -> Option<OwnedHandle> {
        self.stdin_write.take()
    }

    #[cfg(test)]
    pub(crate) fn stats(&self) -> Arc<ChildStats> {
        Arc::clone(&self.stats)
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
        let (abort_flag, _abort_event) = abort;
        let stdout = self.stdout.take().expect("stdout");
        let stderr = self.stderr.take().expect("stderr");
        let expired = |now: Instant| {
            abort_flag.load(Ordering::Acquire) || deadline.is_some_and(|dl| now >= dl)
        };
        if expired(Instant::now()) {
            self.job.retired.store(true, Ordering::Release);
            self.job.kill_all();
            return ChildOutcome {
                exit_code: 124,
                reaped_helpers: 0,
                timed_out: true,
            };
        }

        let (tx, rx) = sync_channel::<Event>(QUEUE_CHUNKS);
        let stop = Arc::new(AtomicBool::new(false));
        spawn_reader(stdout, true, tx.clone(), Arc::clone(&stop), Arc::clone(&self.stats));
        spawn_reader(stderr, false, tx.clone(), Arc::clone(&stop), Arc::clone(&self.stats));
        spawn_waiter(self.pid, tx);

        let mut eof = [false, false];
        let mut exit: Option<(i32, Instant)> = None;
        let mut helpers_killed = false;
        let mut reaped_helpers = 0usize;
        let mut timed_out = false;

        let mut push = |ev: Event,
                        eof: &mut [bool; 2],
                        exit: &mut Option<(i32, Instant)>,
                        hooks: &mut ChildHooks<'_>| match ev {
            Event::Data(is_out, bytes) => {
                self.stats.queued_bytes.fetch_sub(bytes.len(), Ordering::Relaxed);
                if is_out {
                    stdout_sink.push(&bytes);
                } else {
                    stderr_sink.push(&bytes);
                }
            }
            Event::Eof(is_out) => {
                let slot = &mut eof[usize::from(!is_out)];
                if !*slot {
                    *slot = true;
                    hooks.notify_pipe_eof(is_out);
                }
            }
            Event::Exit(code) => {
                if exit.is_none() {
                    *exit = Some((code, Instant::now()));
                    hooks.notify_primary_exit(code);
                }
            }
        };

        loop {
            let now = Instant::now();
            if expired(now) {
                timed_out = true;
                break;
            }
            let pipes_done = eof[0] && eof[1];
            let mut wake = now + TICK;
            if let Some((_, exited_at)) = exit {
                match mode {
                    ChildMode::Session if pipes_done => break,
                    ChildMode::Session => {}
                    ChildMode::OneShot if pipes_done => {
                        // Kill leftovers that closed their pipes (e.g. `sleep 30 >/dev/null &`).
                        self.job.kill_all();
                        break;
                    }
                    ChildMode::OneShot => {
                        let reap_at = exited_at + HELPER_REAP_DELAY;
                        let cut_at = reap_at + ORPHAN_PIPE_GRACE;
                        if !helpers_killed && now >= reap_at {
                            helpers_killed = true;
                            if self.job.kill_all() {
                                reaped_helpers = 1;
                            }
                        }
                        if now >= cut_at {
                            break;
                        }
                        wake = wake.min(if helpers_killed { cut_at } else { reap_at });
                    }
                }
            }
            if let Some(dl) = deadline {
                wake = wake.min(dl);
            }
            match rx.recv_timeout(wake.saturating_duration_since(now)) {
                Ok(ev) => push(ev, &mut eof, &mut exit, &mut hooks),
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => {
                    // Every reader and the waiter ended; only a failed `waitid` gets here without `Exit`.
                    eof = [true, true];
                    if exit.is_none() {
                        push(Event::Exit(1), &mut eof, &mut exit, &mut hooks);
                    }
                }
            }
        }

        if timed_out {
            self.job.kill_all();
            let drain_until = Instant::now() + TIMEOUT_DRAIN;
            while !(eof[0] && eof[1]) {
                let left = drain_until.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    break;
                }
                match rx.recv_timeout(left) {
                    Ok(Event::Exit(_)) => {}
                    Ok(ev) => push(ev, &mut eof, &mut exit, &mut hooks),
                    Err(_) => break,
                }
            }
        }

        stop.store(true, Ordering::Release);
        if timed_out || mode == ChildMode::OneShot {
            self.job.retired.store(true, Ordering::Release);
        }
        ChildOutcome {
            exit_code: if timed_out {
                124
            } else {
                exit.map_or(1, |(code, _)| code)
            },
            reaped_helpers,
            timed_out,
        }
    }
}

fn spawn_reader(
    fd: OwnedFd,
    is_out: bool,
    tx: SyncSender<Event>,
    stop: Arc<AtomicBool>,
    stats: Arc<ChildStats>,
) {
    stats.live_readers.fetch_add(1, Ordering::AcqRel);
    thread::spawn(move || {
        let mut file = std::fs::File::from(fd);
        let mut buf = vec![0u8; READ_CHUNK];
        while !stop.load(Ordering::Acquire) {
            if poll_fd(file.as_raw_fd(), libc::POLLIN, POLL_MS) == 0 {
                continue;
            }
            match file.read(&mut buf) {
                Ok(0) => {
                    let _ = tx.send(Event::Eof(is_out));
                    break;
                }
                Ok(n) => {
                    let queued = stats.queued_bytes.fetch_add(n, Ordering::Relaxed) + n;
                    stats.max_queued_bytes.fetch_max(queued, Ordering::Relaxed);
                    if tx.send(Event::Data(is_out, buf[..n].to_vec())).is_err() {
                        break;
                    }
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        std::io::ErrorKind::WouldBlock | std::io::ErrorKind::Interrupted
                    ) => {}
                Err(_) => {
                    let _ = tx.send(Event::Eof(is_out));
                    break;
                }
            }
        }
        drop(file);
        stats.live_readers.fetch_sub(1, Ordering::AcqRel);
    });
}

/// Reports the primary's exit without reaping it (`WNOWAIT`), so its pid stays reserved.
fn spawn_waiter(pid: libc::pid_t, tx: SyncSender<Event>) {
    thread::spawn(move || {
        // SAFETY: zeroed siginfo_t is a valid out-parameter for waitid.
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        loop {
            let r = unsafe {
                libc::waitid(
                    libc::P_PID,
                    pid as libc::id_t,
                    &mut info,
                    libc::WEXITED | libc::WNOWAIT,
                )
            };
            if r == 0 {
                break;
            }
            if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
                return;
            }
        }
        let code = match info.si_code {
            libc::CLD_EXITED => info.si_status,
            libc::CLD_KILLED | libc::CLD_DUMPED => 128 + info.si_status,
            _ => 1,
        };
        let _ = tx.send(Event::Exit(code));
    });
}

/// Blocking write of all of `data`; gives up once the owning job is terminated or finished.
pub fn write_all_handle(handle: &OwnedHandle, mut data: &[u8]) -> Result<(), String> {
    let fd = handle
        .fd
        .as_ref()
        .ok_or_else(|| "write to a closed handle".to_string())?
        .as_raw_fd();
    let retired = || {
        handle
            .retired
            .as_ref()
            .is_some_and(|r| r.load(Ordering::Acquire))
    };
    while !data.is_empty() {
        if retired() {
            return Err("process terminated".to_string());
        }
        // SAFETY: writing from a valid slice to an fd we own.
        let n = unsafe { libc::write(fd, data.as_ptr().cast(), data.len()) };
        if n >= 0 {
            data = &data[n as usize..];
            continue;
        }
        let err = std::io::Error::last_os_error();
        match err.kind() {
            std::io::ErrorKind::Interrupted => {}
            std::io::ErrorKind::WouldBlock => {
                poll_fd(fd, libc::POLLOUT, POLL_MS);
            }
            _ => return Err(format!("stdin write failed: {err}")),
        }
    }
    Ok(())
}

fn path_of(env: &HashMap<OsString, OsString>) -> Option<&OsString> {
    env.get(OsStr::new("PATH"))
}

/// Resolves an executable the POSIX way: names with `/` against `cwd`, others through `PATH`.
pub fn resolve_executable(
    cmd_name: &OsStr,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<PathBuf, String> {
    let raw = cmd_name.to_string_lossy();
    if raw.is_empty() || raw.contains('\0') {
        return Err(format!("{raw}: command not found"));
    }
    which::which_in(cmd_name, path_of(env), cwd).map_err(|_| format!("{raw}: command not found"))
}

pub fn resolve_all_executables(
    cmd_name: &OsStr,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Vec<PathBuf> {
    let raw = cmd_name.to_string_lossy();
    if raw.is_empty() || raw.contains('\0') {
        return Vec::new();
    }
    which::which_in_all(cmd_name, path_of(env), cwd)
        .map(Iterator::collect)
        .unwrap_or_default()
}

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
    // Never launch a job that was cancelled or expired while queued.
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
    if let Some(mut reader) = stdin_reader {
        // Detached: the writer stops on EPIPE, EOF, or once the job is retired.
        thread::spawn(move || {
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
        });
    } else {
        drop(stdin_handle);
    }

    let mut stdout_sink = PipeSink::capped(MAX_PIPE_CAPTURE_BYTES);
    let mut stderr_sink = PipeSink::capped(MAX_PIPE_CAPTURE_BYTES);
    let outcome = child.drive(
        ChildMode::OneShot,
        &mut stdout_sink,
        &mut stderr_sink,
        deadline,
        (abort_flag, abort_event),
        ChildHooks::default(),
    );
    drop(child);

    Ok(ExternalResult {
        stdout: stdout_sink.take_bytes(),
        stderr: stderr_sink.take_bytes(),
        exit_code: outcome.exit_code,
        reaped_helpers: outcome.reaped_helpers,
        timed_out: outcome.timed_out,
    })
}

/// `(mount point, file-system name, is_refs)` for the volume holding `path`.
pub fn inspect_volume(path: &Path) -> Option<(String, String, bool)> {
    #[cfg(target_os = "macos")]
    {
        use std::ffi::{CStr, CString};
        use std::os::unix::ffi::OsStrExt;
        let c_path = CString::new(path.as_os_str().as_bytes()).ok()?;
        // SAFETY: zeroed statfs is a valid out-parameter; the name fields are NUL-terminated.
        let mut st: libc::statfs = unsafe { std::mem::zeroed() };
        if unsafe { libc::statfs(c_path.as_ptr(), &mut st) } != 0 {
            return None;
        }
        let text = |field: &[libc::c_char]| {
            unsafe { CStr::from_ptr(field.as_ptr()) }
                .to_string_lossy()
                .into_owned()
        };
        Some((text(&st.f_mntonname), text(&st.f_fstypename), false))
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = path;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    use std::sync::atomic::AtomicI32;

    /// A process that leaves our group (`setsid`), prints `ready <pid>` and then sleeps.
    /// `<&0` keeps the real stdin (a background job would get /dev/null), so it holds both pipes open.
    const ESCAPEE: &str = r#"perl -MPOSIX -e 'POSIX::setsid(); $|=1; print "ready $$\n"; sleep 30' <&0 & sleep 30"#;

    fn env() -> HashMap<OsString, OsString> {
        cached_process_env()
    }

    fn sh(script: &str) -> (PathBuf, Vec<OsString>) {
        (PathBuf::from("/bin/sh"), vec!["-c".into(), script.into()])
    }

    fn run(script: &str, deadline: Option<Instant>, abort: &AtomicBool) -> ExternalResult {
        let (prog, args) = sh(script);
        run_external::<Cursor<Vec<u8>>>(&prog, &args, &std::env::temp_dir(), &env(), None, deadline, abort, None)
            .unwrap()
    }

    fn alive(pid: libc::pid_t) -> bool {
        unsafe { libc::kill(pid, 0) == 0 }
    }

    fn wait_gone(pid: libc::pid_t, within: Duration) -> bool {
        let end = Instant::now() + within;
        while Instant::now() < end {
            if !alive(pid) {
                return true;
            }
            thread::sleep(Duration::from_millis(10));
        }
        !alive(pid)
    }

    #[test]
    fn exit_code_passes_through_and_signal_maps_to_128_plus_n() {
        let no = AtomicBool::new(false);
        assert_eq!(run("exit 7", None, &no).exit_code, 7);
        assert_eq!(run("kill -9 $$", None, &no).exit_code, 128 + 9);
    }

    #[test]
    fn stdin_is_fed_then_closed() {
        let no = AtomicBool::new(false);
        let r = run_external(
            Path::new("/bin/cat"),
            &[],
            &std::env::temp_dir(),
            &env(),
            Some(Cursor::new(b"hello".to_vec())),
            None,
            &no,
            None,
        )
        .unwrap();
        assert_eq!(r.exit_code, 0);
        assert_eq!(r.stdout, b"hello");
    }

    #[test]
    fn capped_sink_truncates() {
        let (prog, args) = sh("head -c 100000 /dev/zero");
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        drop(child.take_stdin_write());
        let mut out = PipeSink::capped(1000);
        let mut err = PipeSink::capped(1000);
        let no = AtomicBool::new(false);
        let o = child.drive(ChildMode::OneShot, &mut out, &mut err, None, (&no, None), ChildHooks::default());
        assert_eq!(o.exit_code, 0);
        assert!(out.was_truncated());
        assert_eq!(out.take_bytes().len(), 1000);
    }

    #[test]
    fn deadline_returns_124_promptly() {
        let no = AtomicBool::new(false);
        let deadline = Instant::now() + Duration::from_millis(100);
        let r = run("sleep 30", Some(deadline), &no);
        assert_eq!(r.exit_code, 124);
        assert!(r.timed_out);
        assert!(Instant::now() < deadline + Duration::from_millis(200));
    }

    #[test]
    fn background_helper_holding_stdout_is_killed() {
        let no = AtomicBool::new(false);
        let t0 = Instant::now();
        let r = run("sleep 30 & echo $!", None, &no);
        assert!(t0.elapsed() < Duration::from_secs(1), "took {:?}", t0.elapsed());
        assert_eq!(r.exit_code, 0);
        assert_eq!(r.reaped_helpers, 1);
        let pid: libc::pid_t = String::from_utf8_lossy(&r.stdout).trim().parse().unwrap();
        assert!(wait_gone(pid, Duration::from_millis(500)), "sleeper {pid} survived");
    }

    #[test]
    fn pre_set_abort_never_spawns() {
        let marker = std::env::temp_dir().join(format!("fastsh-abort-marker-{}", std::process::id()));
        let _ = std::fs::remove_file(&marker);
        let yes = AtomicBool::new(true);
        let r = run(&format!("touch '{}'", marker.display()), None, &yes);
        assert_eq!(r.exit_code, 124);
        thread::sleep(Duration::from_millis(100));
        assert!(!marker.exists());
    }

    #[test]
    fn abort_flag_ends_drive_quickly() {
        let abort = Arc::new(AtomicBool::new(false));
        let set_at = Arc::new(Mutex::new(None::<Instant>));
        {
            let (abort, set_at) = (Arc::clone(&abort), Arc::clone(&set_at));
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(100));
                *set_at.lock().unwrap() = Some(Instant::now());
                abort.store(true, Ordering::Release);
            });
        }
        let r = run("sleep 30", None, &abort);
        let ended = Instant::now();
        assert_eq!(r.exit_code, 124);
        let set = set_at.lock().unwrap().unwrap();
        assert!(ended - set < Duration::from_millis(100), "took {:?}", ended - set);
    }

    #[test]
    fn session_returns_after_exit_and_both_eofs() {
        let (prog, args) = sh("echo x; echo y >&2");
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        drop(child.take_stdin_write());
        let mut out = PipeSink::capped(1000);
        let mut err = PipeSink::capped(1000);
        let no = AtomicBool::new(false);
        let exits = AtomicI32::new(-1);
        let mut on_exit = |c: i32| exits.store(c, Ordering::Relaxed);
        let hooks = ChildHooks {
            on_primary_exit: Some(&mut on_exit),
            ..ChildHooks::default()
        };
        let o = child.drive(ChildMode::Session, &mut out, &mut err, None, (&no, None), hooks);
        assert_eq!(o.exit_code, 0);
        assert_eq!(exits.load(Ordering::Relaxed), 0);
        assert_eq!(out.take_bytes(), b"x\n");
        assert_eq!(err.take_bytes(), b"y\n");
    }

    #[test]
    fn leader_stays_a_zombie_until_job_drop() {
        let (prog, args) = sh("exit 0");
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        drop(child.take_stdin_write());
        let pid = child.pid() as libc::pid_t;
        let (mut out, mut err) = (PipeSink::capped(10), PipeSink::capped(10));
        let no = AtomicBool::new(false);
        child.drive(ChildMode::Session, &mut out, &mut err, None, (&no, None), ChildHooks::default());
        terminate_job(child.job(), 1);
        assert!(alive(pid), "leader reaped before JobHandle drop");
        drop(child);
        assert!(!alive(pid), "leader not reaped on JobHandle drop");
    }

    /// Reads the child's stdout fd until the escapee reports `ready <pid>`.
    fn wait_ready(fd: &OwnedFd) -> libc::pid_t {
        let mut file = std::fs::File::from(fd.try_clone().unwrap());
        let mut got = Vec::new();
        let end = Instant::now() + Duration::from_secs(5);
        let mut buf = [0u8; 256];
        while Instant::now() < end {
            poll_fd(file.as_raw_fd(), libc::POLLIN, 50);
            if let Ok(n) = file.read(&mut buf) {
                got.extend_from_slice(&buf[..n]);
            }
            let text = String::from_utf8_lossy(&got);
            if let Some(line) = text.lines().find(|l| l.starts_with("ready ")) {
                return line[6..].trim().parse().unwrap();
            }
        }
        panic!("escapee never became ready");
    }

    #[test]
    fn escaped_grandchild_pipe_is_cut_after_grace_and_readers_stop() {
        let (prog, args) = sh(ESCAPEE);
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        drop(child.take_stdin_write());
        let escapee = wait_ready(child.stdout.as_ref().unwrap());
        let stats = child.stats();
        // The primary exits now; the escapee still holds stdout.
        unsafe { libc::kill(child.pid() as libc::pid_t, libc::SIGKILL) };
        let t0 = Instant::now();
        let (mut out, mut err) = (PipeSink::capped(1000), PipeSink::capped(1000));
        let no = AtomicBool::new(false);
        let o = child.drive(ChildMode::OneShot, &mut out, &mut err, None, (&no, None), ChildHooks::default());
        assert!(t0.elapsed() < Duration::from_secs(1), "took {:?}", t0.elapsed());
        assert_eq!(o.exit_code, 128 + 9);
        let end = Instant::now() + Duration::from_millis(200);
        while stats.live_readers.load(Ordering::Acquire) != 0 && Instant::now() < end {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(stats.live_readers.load(Ordering::Acquire), 0);
        unsafe { libc::kill(escapee, libc::SIGKILL) };
    }

    #[test]
    fn blocked_stdin_write_fails_soon_after_terminate_job() {
        let (prog, args) = sh(ESCAPEE);
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        let escapee = wait_ready(child.stdout.as_ref().unwrap());
        let stdin = child.take_stdin_write().unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || {
            let r = write_all_handle(&stdin, &vec![b'x'; 2 * 1024 * 1024]);
            let _ = tx.send((r, Instant::now()));
        });
        thread::sleep(Duration::from_millis(100));
        assert!(rx.try_recv().is_err(), "write should still be blocked");
        let t0 = Instant::now();
        terminate_job(child.job(), 1);
        let (r, done) = rx.recv_timeout(Duration::from_secs(2)).expect("write never returned");
        assert!(r.is_err());
        assert!(done - t0 < Duration::from_millis(200), "took {:?}", done - t0);
        unsafe { libc::kill(escapee, libc::SIGKILL) };
    }

    #[test]
    fn slow_consumer_bounds_queued_output() {
        let (prog, args) = sh("yes");
        let mut child = ManagedChild::spawn(&prog, &args, &std::env::temp_dir(), &env()).unwrap();
        drop(child.take_stdin_write());
        let stats = child.stats();
        let mut out = PipeSink::stream(|_| thread::sleep(Duration::from_millis(5)));
        let mut err = PipeSink::capped(10);
        let no = AtomicBool::new(false);
        let deadline = Some(Instant::now() + Duration::from_millis(500));
        child.drive(ChildMode::OneShot, &mut out, &mut err, deadline, (&no, None), ChildHooks::default());
        // The channel holds QUEUE_CHUNKS; each reader may hold one more chunk while its send blocks.
        let max = stats.max_queued_bytes.load(Ordering::Relaxed);
        assert!(max > 0);
        assert!(max <= (QUEUE_CHUNKS + 2) * READ_CHUNK, "queued {max} bytes");
    }

    #[test]
    fn resolve_executable_uses_path_and_cwd() {
        let e = env();
        let cwd = std::env::temp_dir();
        assert_eq!(resolve_executable(OsStr::new("sh"), &cwd, &e).unwrap(), PathBuf::from("/bin/sh"));
        assert_eq!(
            resolve_executable(OsStr::new("no-such-cmd-fastsh"), &cwd, &e).unwrap_err(),
            "no-such-cmd-fastsh: command not found"
        );
        assert!(resolve_all_executables(OsStr::new("sh"), &cwd, &e).contains(&PathBuf::from("/bin/sh")));
    }
}
