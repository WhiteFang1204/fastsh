//! Platform-neutral runner types shared by `runner_win` and `runner_unix`.

use std::collections::HashMap;
use std::ffi::OsString;
use std::sync::OnceLock;

pub(crate) const MAX_PIPE_CAPTURE_BYTES: usize = 16 * 1024 * 1024;

/// When a bounded pipe capture truncates a valid UTF-8 stream mid-codepoint,
/// drop the trailing incomplete 1-3 byte sequence so `decode_vec_smart` stays
/// in UTF-8 mode instead of triggering whole-buffer legacy-fallback mojibake.
pub(crate) fn trim_truncated_utf8_tail(buf: &mut Vec<u8>) {
    if let Err(err) = std::str::from_utf8(buf) {
        if err.error_len().is_none() {
            buf.truncate(err.valid_up_to());
        }
    }
}
/// Result from `run_external`.
pub struct ExternalResult {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit_code: i32,
    pub reaped_helpers: usize,
    pub timed_out: bool,
}

static ENV_CACHE: OnceLock<HashMap<OsString, OsString>> = OnceLock::new();

/// Returns a borrowed reference to the cached process environment snapshot (zero cloning).
pub fn cached_process_env_ref() -> &'static HashMap<OsString, OsString> {
    ENV_CACHE.get_or_init(|| std::env::vars_os().collect())
}

/// Returns a cached snapshot of the process environment to avoid scanning PEB on every job.
pub fn cached_process_env() -> HashMap<OsString, OsString> {
    cached_process_env_ref().clone()
}

pub(crate) type StreamChunkCb = Box<dyn FnMut(&[u8]) + Send>;

/// Sink for IOCP pipe reads (`run_external` uses `Capped`, `session.rs` uses `Stream`).
pub(crate) enum PipeSink {
    Capped {
        buf: Vec<u8>,
        max_bytes: usize,
        truncated: bool,
    },
    Stream(StreamChunkCb),
}

impl PipeSink {
    pub(crate) fn capped(max_bytes: usize) -> Self {
        Self::Capped {
            buf: Vec::new(),
            max_bytes,
            truncated: false,
        }
    }

    pub(crate) fn stream<F: FnMut(&[u8]) + Send + 'static>(f: F) -> Self {
        Self::Stream(Box::new(f))
    }

    pub(crate) fn push(&mut self, chunk: &[u8]) {
        if chunk.is_empty() {
            return;
        }
        match self {
            Self::Capped {
                buf,
                max_bytes,
                truncated,
            } => {
                if buf.len() < *max_bytes {
                    let take = chunk.len().min(*max_bytes - buf.len());
                    buf.extend_from_slice(&chunk[..take]);
                    if take < chunk.len() {
                        *truncated = true;
                    }
                } else {
                    *truncated = true;
                }
            }
            Self::Stream(cb) => cb(chunk),
        }
    }

    pub(crate) fn take_bytes(&mut self) -> Vec<u8> {
        match self {
            Self::Capped { buf, truncated, .. } => {
                let mut out = std::mem::take(buf);
                if *truncated {
                    trim_truncated_utf8_tail(&mut out);
                }
                out
            }
            Self::Stream(_) => Vec::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn was_truncated(&self) -> bool {
        match self {
            Self::Capped { truncated, .. } => *truncated,
            Self::Stream(_) => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ChildMode {
    OneShot,
    Session,
}

#[derive(Default)]
pub(crate) struct ChildHooks<'a> {
    pub(crate) on_primary_exit: Option<&'a mut (dyn FnMut(i32) + Send)>,
    pub(crate) on_stdout_eof: Option<&'a mut (dyn FnMut() + Send)>,
    pub(crate) on_stderr_eof: Option<&'a mut (dyn FnMut() + Send)>,
}

impl ChildHooks<'_> {
    pub(crate) fn notify_primary_exit(&mut self, code: i32) {
        if let Some(cb) = self.on_primary_exit.as_mut() {
            cb(code);
        }
    }

    pub(crate) fn notify_pipe_eof(&mut self, is_stdout: bool) {
        if is_stdout {
            if let Some(cb) = self.on_stdout_eof.as_mut() {
                cb();
            }
        } else if let Some(cb) = self.on_stderr_eof.as_mut() {
            cb();
        }
    }
}

pub(crate) struct ChildOutcome {
    pub(crate) exit_code: i32,
    pub(crate) reaped_helpers: usize,
    pub(crate) timed_out: bool,
}

