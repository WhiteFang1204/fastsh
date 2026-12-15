use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use crate::runner::OwnedHandle;

use super::ExecStats;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PathAccess {
    Read,
    Write,
    Unlink,
}

/// The platform null device every null-device spelling resolves to.
#[cfg(windows)]
pub(crate) const NULL_DEVICE: &str = "NUL";
#[cfg(not(windows))]
pub(crate) const NULL_DEVICE: &str = "/dev/null";

/// Returns `true` when `raw` names the null device: on Windows any POSIX or Win32 spelling
/// (`/dev/null`, `NUL`, `\\.\NUL`), on unix exactly `/dev/null` (`NUL` is an ordinary file name there).
/// Checked centrally so built-in readers never touch `symlink_metadata("NUL")` (`os error 1`)
/// and never join `"NUL"` onto `cwd` under `--root`.
pub(crate) fn is_null_device(raw: &str) -> bool {
    if !cfg!(windows) {
        return raw == "/dev/null";
    }
    raw.eq_ignore_ascii_case("/dev/null")
        || raw.eq_ignore_ascii_case("nul")
        || raw.eq_ignore_ascii_case(r"\\.\nul")
        || raw.eq_ignore_ascii_case(r"\\?\nul")
}

#[derive(Clone)]
pub(crate) struct ExecCtx {
    pub stats: Arc<ExecStats>,
    pub root: Option<PathBuf>,
    pub abort_event: Option<Arc<OwnedHandle>>,
    pub allowed_read_files: Arc<Vec<PathBuf>>,
}

impl ExecCtx {
    pub fn resolve_path(
        &self,
        cwd: &Path,
        raw: &str,
        access: PathAccess,
    ) -> Result<PathBuf, String> {
        // The null device is neither inside nor outside `--root`: never join it onto `cwd`.
        // On unix `/dev/null` is a real path, so unlinking it goes through normal containment.
        if is_null_device(raw) && (cfg!(windows) || access != PathAccess::Unlink) {
            return Ok(PathBuf::from(NULL_DEVICE));
        }
        let candidate = resolve_arg_path(cwd, raw);
        let resolved = match &self.root {
            Some(r) => match check_path_within_clean_root(r, &candidate, access) {
                Ok(p) => p,
                Err(_) => {
                    if access == PathAccess::Read && !self.allowed_read_files.is_empty() {
                        if let Ok(canon) = canonicalize_clean(&candidate) {
                            if self
                                .allowed_read_files
                                .iter()
                                .any(|allowed| paths_equal_ci(allowed, &canon))
                            {
                                return Ok(canon);
                            }
                        }
                    }
                    return Err(blocked_root_path_err(raw, r));
                }
            },
            None => candidate,
        };
        if access != PathAccess::Read {
            if let Some(bad) = raw_win32_trailing_dot_or_space_segment(raw) {
                return Err(format!(
                    "Windows trailing dot or space not allowed in '{raw}' (segment '{bad}')"
                ));
            }
        }
        Ok(resolved)
    }

    pub(crate) fn set_fallback_pref(&self, pref: crate::encoding::FallbackPreference) {
        self.stats.meta.lock().fallback_pref = Some(pref);
    }

    pub(crate) fn record_fallback_from_env(
        &self,
        env: &std::collections::HashMap<std::ffi::OsString, std::ffi::OsString>,
    ) {
        self.set_fallback_pref(crate::encoding::fallback_preference_from_env_map(Some(env)));
    }

    pub(crate) fn fallback_preference(&self) -> crate::encoding::FallbackPreference {
        if let Some(pref) = self.stats.meta.lock().fallback_pref {
            return pref;
        }
        crate::encoding::fallback_preference_from_env_map(None)
    }

    pub(crate) fn record_lossy_replacements(&self, count: usize) {
        if count > 0 {
            self.stats
                .lossy_replacements
                .fetch_add(count, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

/// Normalizes `/f/...`, `F:/...`, and `F:\...` into a native Windows `PathBuf`.
/// Passes surrounding whitespace through verbatim: quoting decides the filename,
/// while directory entry points (`resolve_cwd`, CLI `--cwd`, `SessionManager`) trim explicitly.
pub fn normalize_windows_path(raw: &str) -> PathBuf {
    if !cfg!(windows) {
        return PathBuf::from(raw);
    }
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'/' && bytes[1].is_ascii_alphabetic() {
        if bytes.len() == 2 {
            let drive = (bytes[1] as char).to_ascii_uppercase();
            return PathBuf::from(format!("{drive}:\\"));
        }
        if bytes[2] == b'/' || bytes[2] == b'\\' {
            let drive = (bytes[1] as char).to_ascii_uppercase();
            let rest = &raw[3..];
            if memchr::memchr(b'/', rest.as_bytes()).is_some() {
                let norm = rest.replace('/', "\\");
                return PathBuf::from(format!("{drive}:\\{norm}"));
            }
            return PathBuf::from(format!("{drive}:\\{rest}"));
        }
    }
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        if bytes.len() >= 3
            && bytes[0].is_ascii_uppercase()
            && bytes[2] == b'\\'
            && memchr::memchr(b'/', bytes).is_none()
        {
            return PathBuf::from(raw);
        }
        let drive = (bytes[0] as char).to_ascii_uppercase();
        let rest = &raw[2..];
        if rest.is_empty() {
            return PathBuf::from(format!("{drive}:\\"));
        }
        if memchr::memchr(b'/', rest.as_bytes()).is_some() {
            let normalized_rest = rest.replace('/', "\\");
            return PathBuf::from(format!("{drive}:{normalized_rest}"));
        }
        return PathBuf::from(format!("{drive}:{rest}"));
    }
    if memchr::memchr(b'/', bytes).is_some() {
        PathBuf::from(raw.replace('/', "\\"))
    } else {
        PathBuf::from(raw)
    }
}

/// Canonicalizes an existing path and strips the Windows `\\?\` verbatim prefix
/// only when the stripped path fits safely within legacy `MAX_PATH` (<= 240 UTF-16 units).
pub fn canonicalize_clean(path: &Path) -> io::Result<PathBuf> {
    let canon = fs::canonicalize(path)?;
    let s = canon.to_string_lossy();
    if let Some(stripped) = s.strip_prefix(r"\\?\UNC\") {
        let unc = format!(r"\\{stripped}");
        if unc.encode_utf16().count() > 240 {
            Ok(canon)
        } else {
            Ok(PathBuf::from(unc))
        }
    } else if let Some(stripped) = s.strip_prefix(r"\\?\") {
        if stripped.encode_utf16().count() > 240 {
            Ok(canon)
        } else {
            Ok(PathBuf::from(stripped))
        }
    } else {
        Ok(canon)
    }
}

/// Resolves and canonicalizes a `--root` fence directory.
pub fn resolve_root_dir(raw: &str) -> anyhow::Result<PathBuf> {
    if raw.trim().is_empty() {
        anyhow::bail!("root path cannot be empty");
    }
    let abs = resolve_cwd(Some(raw))?;
    let clean = canonicalize_clean(&abs)?;
    if !clean.is_dir() {
        anyhow::bail!("root path is not a directory: {}", clean.display());
    }
    Ok(clean)
}

pub(super) fn normalize_lexical_components(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(s) => out.push(s),
        }
    }
    out
}

#[inline]
fn os_str_eq_ci(a: &std::ffi::OsStr, b: &std::ffi::OsStr) -> bool {
    // Unix names are case-sensitive; an exact compare can only fail closed on a case-insensitive volume.
    if !cfg!(windows) {
        return a == b;
    }
    let ab = a.as_encoded_bytes();
    let bb = b.as_encoded_bytes();
    if ab.eq_ignore_ascii_case(bb) {
        return true;
    }
    if ab.is_ascii() && bb.is_ascii() {
        return false;
    }
    a.to_string_lossy().to_lowercase() == b.to_string_lossy().to_lowercase()
}

/// Namespace-agnostic, case-insensitive component equality (`\\?\C:` == `C:`,
/// `\\?\UNC\srv\sh` == `\\srv\sh`, ASCII fast path with Unicode fallback).
#[inline]
pub(crate) fn path_components_eq_ci(a: Component<'_>, b: Component<'_>) -> bool {
    use std::path::Prefix;
    match (a, b) {
        (Component::Prefix(pa), Component::Prefix(pb)) => match (pa.kind(), pb.kind()) {
            (Prefix::Disk(da) | Prefix::VerbatimDisk(da), Prefix::Disk(db) | Prefix::VerbatimDisk(db)) => {
                da.eq_ignore_ascii_case(&db)
            }
            (
                Prefix::UNC(sa, sha) | Prefix::VerbatimUNC(sa, sha),
                Prefix::UNC(sb, shb) | Prefix::VerbatimUNC(sb, shb),
            ) => os_str_eq_ci(sa, sb) && os_str_eq_ci(sha, shb),
            (Prefix::Verbatim(va), Prefix::Verbatim(vb)) => os_str_eq_ci(va, vb),
            _ => os_str_eq_ci(pa.as_os_str(), pb.as_os_str()),
        },
        (Component::RootDir, Component::RootDir)
        | (Component::CurDir, Component::CurDir)
        | (Component::ParentDir, Component::ParentDir) => true,
        (Component::Normal(na), Component::Normal(nb)) => os_str_eq_ci(na, nb),
        _ => false,
    }
}

pub(crate) fn path_starts_with_ci(candidate: &Path, root: &Path) -> bool {
    let mut c_it = candidate.components();
    for r_comp in root.components() {
        let Some(c_comp) = c_it.next() else {
            return false;
        };
        if !path_components_eq_ci(c_comp, r_comp) {
            return false;
        }
    }
    true
}

pub(crate) fn paths_equal_ci(a: &Path, b: &Path) -> bool {
    let mut ac = a.components();
    let mut bc = b.components();
    loop {
        match (ac.next(), bc.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) => {
                if !path_components_eq_ci(x, y) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

/// Returns `Some(segment)` if any non-`.` / non-`..` segment of `raw` ends with
/// `.` or `' '` — non-verbatim Win32 APIs silently strip trailing dots and spaces,
/// so `'real.'` or `'real '` aliases `'real'` and `'sub./x'` aliases `'sub/x'`.
pub(crate) fn raw_win32_trailing_dot_or_space_segment(raw: &str) -> Option<&str> {
    if !cfg!(windows) {
        return None;
    }
    let bytes = raw.as_bytes();
    let without_drive = if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        &raw[2..]
    } else {
        raw
    };
    for seg in without_drive.split(['/', '\\']) {
        if seg.is_empty() || seg == "." || seg == ".." {
            continue;
        }
        if seg.ends_with('.') || seg.ends_with(' ') {
            return Some(seg);
        }
    }
    None
}

/// Returns `Some(".")` or `Some("..")` if `raw`'s final lexical path segment
/// (ignoring trailing separators and any leading Windows drive prefix like `C:`)
/// consists solely of `.` and `' '` — non-verbatim Win32 APIs strip trailing dots
/// and spaces, so `.`, `..`, `...`, `. `, ` .`, `.. `, `   `, and `sub/...` all
/// alias the current directory or its parent.
pub(crate) fn raw_trailing_dot_or_space_component(raw: &str) -> Option<&'static str> {
    if !cfg!(windows) {
        // Unix keeps trailing dots and spaces: only `.` and `..` themselves alias a directory.
        return match raw.trim_end_matches('/').rsplit('/').next() {
            Some(".") => Some("."),
            Some("..") => Some(".."),
            _ => None,
        };
    }
    let trimmed = raw.trim_end_matches(['/', '\\']);
    let bytes = trimmed.as_bytes();
    let without_drive = if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        &trimmed[2..]
    } else {
        trimmed
    };
    let last = without_drive.rsplit(['/', '\\']).next().unwrap_or(without_drive);
    if last.is_empty() || !last.bytes().all(|b| matches!(b, b'.' | b' ')) {
        return None;
    }
    Some(if last.trim_end_matches(' ') == ".." {
        ".."
    } else {
        "."
    })
}

/// Returns `true` when raw user path syntax explicitly demands a directory target:
/// trailing `/` or `\` (even followed by trailing Win32 spaces like `'dir/ '`),
/// or a trailing Win32 dot/space-only component (`.`, `..`, `...`, `dir/.`, `dir/...`).
pub(crate) fn raw_implies_dir_target(raw: &str) -> bool {
    if raw.is_empty() {
        return false;
    }
    if !cfg!(windows) {
        return raw.ends_with('/') || raw_trailing_dot_or_space_component(raw).is_some();
    }
    let no_trail_sp = raw.trim_end_matches(' ');
    no_trail_sp.ends_with('/')
        || no_trail_sp.ends_with('\\')
        || raw_trailing_dot_or_space_component(raw).is_some()
}

/// Rejects NTFS Alternate Data Streams (`:` in normal components) and Windows
/// reserved DOS device names (`CON`, `PRN`, `AUX`, `NUL`, `COM1`..`COM9`,
/// `LPT1`..`LPT9`, `CONIN$`, `CONOUT$`) on file-creation / write paths.
pub(crate) fn validate_safe_write_path_components(path: &Path, allow_nul: bool) -> io::Result<()> {
    if !cfg!(windows) {
        return Ok(());
    }
    for comp in path.components() {
        if let Component::Normal(seg) = comp {
            let s = seg.to_string_lossy();
            if s.contains(':') {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "NTFS alternate data stream not allowed in '{}'",
                        path.display()
                    ),
                ));
            }
            if s.ends_with('.') || s.ends_with(' ') {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "Windows trailing dot or space not allowed in '{}'",
                        path.display()
                    ),
                ));
            }
            let stem = s.split('.').next().unwrap_or("").trim_end_matches(' ');
            if is_windows_reserved_device_name(stem, allow_nul) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "Windows reserved device name not allowed in '{}'",
                        path.display()
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn is_windows_reserved_device_name(stem: &str, allow_nul: bool) -> bool {
    if allow_nul && stem.eq_ignore_ascii_case("NUL") {
        return false;
    }
    matches!(
        stem.to_ascii_uppercase().as_str(),
        "CON"
            | "PRN"
            | "AUX"
            | "NUL"
            | "CONIN$"
            | "CONOUT$"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
    )
}

pub(super) fn blocked_root_err() -> String {
    "[blocked by --root: path escapes allowed root]".to_string()
}

pub(super) fn blocked_root_path_err(operand: &str, root: &Path) -> String {
    format!(
        "[blocked by --root: '{operand}' escapes allowed root '{}']",
        root.display()
    )
}

/// Fail-closed root containment check when `clean_root` is already canonicalized.
/// Uses a single-syscall `canonicalize_clean` fast path whenever the path contains
/// no `..` components, falling back to eager step-by-step canonicalization when `..`
/// is present so `escape_junction/..` still fails closed.
pub(crate) fn check_path_within_clean_root(
    clean_root: &Path,
    candidate: &Path,
    access: PathAccess,
) -> Result<PathBuf, String> {
    // Reject drive-relative paths like `D:foo` unless already joined cleanly
    let mut comps = candidate.components();
    if let Some(Component::Prefix(_)) = comps.next() {
        if !candidate.has_root() {
            return Err(blocked_root_err());
        }
    }

    let raw_abs = std::path::absolute(candidate).map_err(|_| blocked_root_err())?;

    // If `..` appears anywhere in the path, walk step-by-step so an intermediate
    // junction/symlink escaping root cannot be lexically folded away by `..`.
    if raw_abs.components().any(|c| matches!(c, Component::ParentDir)) {
        return check_path_within_clean_root_stepwise(clean_root, &raw_abs, access);
    }

    let abs = normalize_lexical_components(&raw_abs);

    // 1. Unlink on a symlink/reparse point: validate only its parent directory.
    if access == PathAccess::Unlink {
        if let Ok(meta) = fs::symlink_metadata(&abs) {
            if is_reparse_or_symlink(&meta) {
                let parent = abs.parent().ok_or_else(blocked_root_err)?;
                let file_name = abs.file_name().ok_or_else(blocked_root_err)?;
                let clean_parent = canonicalize_clean(parent).map_err(|_| blocked_root_err())?;
                if !path_starts_with_ci(&clean_parent, clean_root) {
                    return Err(blocked_root_err());
                }
                return Ok(clean_parent.join(file_name));
            }
        }
    }

    // 2. Single-syscall canonicalization for existing targets.
    match canonicalize_clean(&abs) {
        Ok(canon) => {
            if path_starts_with_ci(&canon, clean_root) {
                return Ok(canon);
            }
            return Err(blocked_root_err());
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(_) => return Err(blocked_root_err()),
    }

    // Reject dangling symlinks/junctions on Read/Write (fail closed).
    if let Ok(meta) = fs::symlink_metadata(&abs) {
        if is_reparse_or_symlink(&meta) {
            return Err(blocked_root_err());
        }
    }

    // 3. Target does not exist: walk up to the first existing ancestor, canonicalize it
    // once, re-attach the missing suffix, and verify containment.
    let mut missing_suffix: Vec<std::ffi::OsString> = Vec::new();
    let mut cur = abs.as_path();
    let clean_ancestor = loop {
        let Some(name) = cur.file_name() else {
            return Err(blocked_root_err());
        };
        missing_suffix.push(name.to_os_string());
        let Some(parent) = cur.parent() else {
            return Err(blocked_root_err());
        };
        cur = parent;
        match canonicalize_clean(cur) {
            Ok(canon) => break canon,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if let Ok(meta) = fs::symlink_metadata(cur) {
                    if is_reparse_or_symlink(&meta) {
                        return Err(blocked_root_err());
                    }
                }
            }
            Err(_) => return Err(blocked_root_err()),
        }
    };

    let mut rebuilt = clean_ancestor;
    for seg in missing_suffix.into_iter().rev() {
        rebuilt.push(seg);
    }
    let final_clean = normalize_lexical_components(&rebuilt);
    if path_starts_with_ci(&final_clean, clean_root) {
        Ok(final_clean)
    } else {
        Err(blocked_root_err())
    }
}

fn check_path_within_clean_root_stepwise(
    clean_root: &Path,
    abs: &Path,
    access: PathAccess,
) -> Result<PathBuf, String> {
    let raw_comps: Vec<Component<'_>> = abs.components().collect();
    let mut cur = PathBuf::new();

    for (idx, comp) in raw_comps.iter().enumerate() {
        let is_last = idx + 1 == raw_comps.len();
        match comp {
            Component::Prefix(p) => cur.push(p.as_os_str()),
            Component::RootDir => cur.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if !cur.pop() {
                    return Err(blocked_root_err());
                }
            }
            Component::Normal(seg) => {
                cur.push(seg);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) => {
                        let is_sym = is_reparse_or_symlink(&meta);
                        if is_last && access == PathAccess::Unlink && is_sym {
                            let parent = cur.parent().ok_or_else(blocked_root_err)?;
                            let clean_parent =
                                canonicalize_clean(parent).map_err(|_| blocked_root_err())?;
                            if !path_starts_with_ci(&clean_parent, clean_root) {
                                return Err(blocked_root_err());
                            }
                            return Ok(clean_parent.join(seg));
                        }
                        cur = canonicalize_clean(&cur).map_err(|_| blocked_root_err())?;
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(_) => return Err(blocked_root_err()),
                }
            }
        }
    }

    let final_clean = normalize_lexical_components(&cur);
    if path_starts_with_ci(&final_clean, clean_root) {
        Ok(final_clean)
    } else {
        Err(blocked_root_err())
    }
}

/// Fail-closed root containment check for Read, Write, and Unlink operations.
pub(crate) fn check_path_within_root_access(
    root: &Path,
    candidate: &Path,
    access: PathAccess,
) -> Result<PathBuf, String> {
    let clean_root = canonicalize_clean(root).map_err(|_| blocked_root_err())?;
    check_path_within_clean_root(&clean_root, candidate, access)
}

pub(crate) fn is_reparse_or_symlink(meta: &fs::Metadata) -> bool {
    meta.file_type().is_symlink() || has_reparse_attr(meta)
}

/// True when Windows marks the entry as a reparse point (junction, mount point); unix has none.
#[cfg(windows)]
pub(crate) fn has_reparse_attr(meta: &fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
    (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0
}

#[cfg(not(windows))]
pub(crate) fn has_reparse_attr(_meta: &fs::Metadata) -> bool {
    false
}

/// Ensures `candidate` (existing or not yet created) stays inside canonical `root`.
pub fn check_path_within_root(root: &Path, candidate: &Path) -> Result<PathBuf, String> {
    check_path_within_root_access(root, candidate, PathAccess::Write)
}

/// Resolves an optional `cwd` string without `\\?\` verbatim prefixes.
pub fn resolve_cwd(cwd: Option<&str>) -> anyhow::Result<PathBuf> {
    let base = std::env::current_dir()?;
    let target = match cwd {
        Some(raw) if !raw.trim().is_empty() => {
            let p = normalize_windows_path(raw.trim());
            if p.is_absolute() {
                p
            } else {
                base.join(p)
            }
        }
        _ => base,
    };
    let abs = std::path::absolute(&target)?;
    Ok(canonicalize_clean(&abs).unwrap_or_else(|_| normalize_lexical_components(&abs)))
}

pub(crate) fn resolve_arg_path(cwd: &Path, raw: &str) -> PathBuf {
    if is_null_device(raw) {
        return PathBuf::from(NULL_DEVICE);
    }
    let p = normalize_windows_path(raw);
    if p.is_absolute() || matches!(p.components().next(), Some(Component::Prefix(_))) {
        p
    } else {
        cwd.join(p)
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    #[test]
    fn null_device_operands_never_join_cwd() {
        let cwd = Path::new(r"C:\work\proj");
        for raw in ["/dev/null", "NUL", "nul", r"\\.\NUL", r"\\?\nul"] {
            assert!(is_null_device(raw), "{raw}");
            assert_eq!(resolve_arg_path(cwd, raw), PathBuf::from("NUL"), "{raw}");
        }
        assert!(!is_null_device("null"));
        assert!(!is_null_device("nul.txt"));
        assert!(!is_null_device("/dev/nullx"));
        assert_eq!(resolve_arg_path(cwd, "nul.txt"), cwd.join("nul.txt"));
        assert_eq!(resolve_arg_path(cwd, "sub/x"), cwd.join(r"sub\x"));
    }

    #[test]
    fn resolve_path_null_device_bypasses_root_join() {
        let root = std::env::temp_dir();
        let ctx = ExecCtx {
            stats: Arc::new(ExecStats::default()),
            root: Some(root.clone()),
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        for access in [PathAccess::Read, PathAccess::Write] {
            assert_eq!(
                ctx.resolve_path(&root, "/dev/null", access).unwrap(),
                PathBuf::from("NUL")
            );
            assert_eq!(ctx.resolve_path(&root, "NUL", access).unwrap(), PathBuf::from("NUL"));
        }
    }
}

#[cfg(all(test, unix))]
mod unix_tests {
    use super::*;
    use std::ffi::OsStr;

    #[test]
    fn unix_paths_are_byte_exact_and_only_dev_null_is_the_null_device() {
        assert_eq!(normalize_windows_path(r"C:\dir\f.txt"), PathBuf::from(r"C:\dir\f.txt"));
        assert_eq!(normalize_windows_path("/a/b/../c"), PathBuf::from("/a/b/../c"));
        assert!(is_null_device("/dev/null"));
        for not_null in ["NUL", "nul", "/DEV/NULL", r"\\.\NUL"] {
            assert!(!is_null_device(not_null), "{not_null}");
        }
        assert!(!os_str_eq_ci(OsStr::new("Repo/x"), OsStr::new("repo/x")));
        assert!(os_str_eq_ci(OsStr::new("repo/x"), OsStr::new("repo/x")));
        assert!(!paths_equal_ci(Path::new("/a/Repo/x"), Path::new("/a/repo/x")));
    }

    #[test]
    fn dev_null_skips_root_join_except_for_unlink() {
        let root = std::env::temp_dir().join(format!("fastsh_fence_unix_{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        let clean_root = canonicalize_clean(&root).unwrap();
        let ctx = ExecCtx {
            stats: Arc::new(ExecStats::default()),
            root: Some(clean_root.clone()),
            abort_event: None,
            allowed_read_files: Arc::new(Vec::new()),
        };
        for access in [PathAccess::Read, PathAccess::Write] {
            assert_eq!(
                ctx.resolve_path(&clean_root, "/dev/null", access).unwrap(),
                PathBuf::from("/dev/null")
            );
        }
        assert!(ctx.resolve_path(&clean_root, "/dev/null", PathAccess::Unlink).is_err());
        assert_eq!(
            ctx.resolve_path(&clean_root, "NUL", PathAccess::Read).unwrap(),
            clean_root.join("NUL")
        );
        let _ = fs::remove_dir_all(&root);
    }
}
