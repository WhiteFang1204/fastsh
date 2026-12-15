//! Explicit opt-in self-updater (`fastsh update [--check]`).
//!
//! Security & reliability invariants:
//! - Strictly opt-in via `fastsh update [--check]` (zero background network calls).
//! - Enforces `SsrfPolicy::Strict` + live env/WinINET proxy support via `web::client_for_strict_url`.
//! - Pins HTTPS downloads strictly to official GitHub release hosts on every hop/redirect.
//! - Verifies downloaded binary SHA-256 against `SHA256SUMS.txt` via Windows CNG (`hash_ops`)
//!   BEFORE swapping the live executable.
//! - Refuses to overwrite dev build trees (`target\debug`, `target\release`) or package-manager
//!   managed paths (`scoop`, `winget`, `WindowsApps`).
//! - Performs Windows rename-while-running atomic swap (`exe -> exe.old.<pid>`, `tmp -> exe`)
//!   with automatic rollback on failure, and sweeps leftover `.old.*`/`.tmp.*` files.
// Only `run_update` is Windows-only; the helpers stay compiled (and tested) everywhere.
#![cfg_attr(not(windows), allow(dead_code, unused_imports))]

use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Duration;

use reqwest::header::{ACCEPT, AUTHORIZATION, LOCATION};
use reqwest::{StatusCode, Url};
use serde::Deserialize;

use crate::{hash_ops, web};

const RELEASES_LATEST_URL: &str = "https://api.github.com/repos/QwinkleTee/fastsh/releases/latest";
const MAX_METADATA_BYTES: usize = 512 * 1024;
const MAX_BINARY_BYTES: usize = 64 * 1024 * 1024;
const MAX_REDIRECTS: usize = 5;
const UPDATE_TIMEOUT_SECS: u64 = 60;

#[derive(Deserialize)]
struct GithubRelease {
    tag_name: String,
    #[serde(default)]
    html_url: String,
    #[serde(default)]
    assets: Vec<GithubAsset>,
}

#[derive(Deserialize)]
struct GithubAsset {
    name: String,
    browser_download_url: String,
}

#[cfg(windows)]
fn current_asset_name() -> Result<&'static str, String> {
    if cfg!(target_arch = "x86_64") {
        Ok("fastsh-windows-x86_64.exe")
    } else if cfg!(target_arch = "aarch64") {
        Ok("fastsh-windows-arm64.exe")
    } else {
        Err(format!(
            "unsupported CPU architecture '{}' for prebuilt Windows release assets",
            std::env::consts::ARCH
        ))
    }
}

fn is_pinned_github_url(url: &Url) -> bool {
    if url.scheme() != "https" {
        return false;
    }
    let Some(host) = url.host_str() else {
        return false;
    };
    let low = host.trim_end_matches('.').to_ascii_lowercase();
    matches!(
        low.as_str(),
        "api.github.com"
            | "github.com"
            | "release-assets.githubusercontent.com"
            | "objects.githubusercontent.com"
    )
}

fn parse_semver(raw: &str) -> Option<(u64, u64, u64)> {
    let trimmed = raw.trim().strip_prefix('v').unwrap_or(raw.trim());
    // Strip pre-release / build metadata only for checking strict stable releases:
    // reject pre-releases (`-rc.1`, `-beta`) from auto-updating stable builds.
    if trimmed.contains('-') {
        return None;
    }
    let core = trimmed.split('+').next().unwrap_or(trimmed);
    let mut parts = core.split('.');
    let major = parts.next()?.parse::<u64>().ok()?;
    let minor = parts.next()?.parse::<u64>().ok()?;
    let patch = parts.next()?.parse::<u64>().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}

fn parse_sha256_for_asset(sums_text: &str, asset_name: &str) -> Result<String, String> {
    // A UTF-8 BOM (common from PowerShell `Out-File`) must not hide the first entry.
    let sums_text = sums_text.strip_prefix('\u{FEFF}').unwrap_or(sums_text);
    for raw_line in sums_text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let Some(hex) = parts.next() else { continue };
        let Some(name_raw) = parts.next() else { continue };
        let name = name_raw.trim_start_matches('*');
        if name.eq_ignore_ascii_case(asset_name) {
            if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!(
                    "invalid SHA-256 entry for '{asset_name}' in SHA256SUMS.txt"
                ));
            }
            return Ok(hex.to_ascii_lowercase());
        }
    }
    Err(format!(
        "SHA256SUMS.txt does not contain a checksum entry for '{asset_name}'"
    ))
}

/// Package manager that owns an executable's location (Issue #121). `fastsh install` uses
/// such binaries in place; `fastsh update` refuses to replace them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ManagedInstallKind {
    Scoop,
    WingetOrMsix,
}

impl ManagedInstallKind {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Scoop => "Scoop",
            Self::WingetOrMsix => "winget/MSIX",
        }
    }
}

/// Lowercase, backslash-separated spelling of `path` with `.`/`..` cleaned lexically.
/// `std::path::absolute` uses `GetFullPathNameW` on Windows, which never follows junctions,
/// so Scoop's `current` junction is preserved.
fn normalized_exe_path(path: &Path) -> String {
    let absolute = std::path::absolute(path);
    let raw = absolute.as_deref().unwrap_or(path).to_string_lossy();
    raw.strip_prefix(r"\\?\")
        .unwrap_or(&raw)
        .to_ascii_lowercase()
        .replace('/', "\\")
}

fn under_scoop_root(lower: &str, root: &Path) -> bool {
    if !root.is_absolute() {
        return false;
    }
    let root = normalized_exe_path(root);
    let root = root.trim_end_matches('\\');
    !root.is_empty()
        && lower
            .strip_prefix(root)
            .is_some_and(|rest| rest.starts_with(r"\apps\") || rest.starts_with(r"\shims\"))
}

fn is_cargo_build(lower: &str) -> bool {
    lower.contains(r"\target\debug\") || lower.contains(r"\target\release\")
}

/// Auto-selects in-place installs only for known package layouts: a source checkout can
/// itself live under a directory named `scoop` or `winget`.
pub(crate) fn detect_managed_install_kind(exe_path: &Path) -> Option<ManagedInstallKind> {
    let lower = normalized_exe_path(exe_path);
    if is_cargo_build(&lower) {
        return None;
    }
    managed_layout(&lower)
}

fn managed_layout(lower: &str) -> Option<ManagedInstallKind> {
    if lower.contains(r"\scoop\apps\")
        || lower.contains(r"\scoop\shims\")
        || ["SCOOP", "SCOOP_GLOBAL"]
            .iter()
            .filter_map(std::env::var_os)
            .any(|root| under_scoop_root(lower, Path::new(&root)))
    {
        return Some(ManagedInstallKind::Scoop);
    }
    if lower.contains(r"\windowsapps\")
        || lower.contains(r"\winget\packages\")
        || lower.contains(r"\winget\links\")
    {
        return Some(ManagedInstallKind::WingetOrMsix);
    }
    None
}

fn check_updatable_exe_path(exe_path: &Path) -> Result<(), String> {
    let lower = normalized_exe_path(exe_path);
    if is_cargo_build(&lower) {
        return Err(format!(
            "refusing to self-update a Cargo build artifact ({}). Install via `fastsh install` or rebuild with `cargo build --release --locked`.",
            exe_path.display()
        ));
    }
    // Keep the original conservative self-update guard even for an unknown layout.
    let managed = if lower.contains(r"\scoop\") {
        Some(ManagedInstallKind::Scoop)
    } else if lower.contains(r"\winget\") {
        Some(ManagedInstallKind::WingetOrMsix)
    } else {
        managed_layout(&lower)
    };
    match managed {
        Some(ManagedInstallKind::Scoop) => Err(format!(
            "fastsh appears to be managed by Scoop ({}). Run `scoop update fastsh` instead.",
            exe_path.display()
        )),
        Some(ManagedInstallKind::WingetOrMsix) => Err(format!(
            "fastsh appears to be managed by winget/MSIX ({}). Run `winget upgrade fastsh` instead.",
            exe_path.display()
        )),
        None => Ok(()),
    }
}

/// Best-effort sweep of leftover `fastsh.exe.old.<pid>` and `fastsh.exe.tmp.<pid>` artifacts
/// next to `exe_path` (locked files still held by an older running MCP server are skipped safely).
/// Only all-digit PID suffixes belong to fastsh; user backups such as `fastsh.exe.old.backup` stay.
pub(crate) fn cleanup_stale_exe_artifacts(exe_path: &Path) {
    let Some(dir) = exe_path.parent() else {
        return;
    };
    let Some(stem_file) = exe_path.file_name().and_then(|n| n.to_str()) else {
        return;
    };
    let prefix_old = format!("{}.old.", stem_file.to_ascii_lowercase());
    let prefix_tmp = format!("{}.tmp.", stem_file.to_ascii_lowercase());
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let name = entry.file_name().to_string_lossy().to_ascii_lowercase();
        let suffix = name
            .strip_prefix(&prefix_old)
            .or_else(|| name.strip_prefix(&prefix_tmp));
        if suffix.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())) {
            let _ = fs::remove_file(entry.path());
        }
    }
}

async fn pinned_get(url_str: &str, accept: &str, send_auth: bool) -> Result<reqwest::Response, String> {
    let token = if send_auth {
        std::env::var("GITHUB_TOKEN")
            .ok()
            .or_else(|| std::env::var("GH_TOKEN").ok())
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    } else {
        None
    };

    let mut cur_url = Url::parse(url_str).map_err(|e| format!("invalid URL '{url_str}': {e}"))?;
    let timeout = Duration::from_secs(UPDATE_TIMEOUT_SECS);
    for hops in 0..=MAX_REDIRECTS {
        if !is_pinned_github_url(&cur_url) {
            return Err(format!(
                "refusing non-GitHub update URL '{}'",
                cur_url.as_str()
            ));
        }
        let (_, client) = web::client_for_strict_url(cur_url.as_str(), None).await?;
        let mut req = client
            .get(cur_url.clone())
            .header(ACCEPT, accept)
            .timeout(timeout);
        // Only send GitHub auth token to api.github.com / github.com, never to redirected blob storage.
        if let Some(ref tok) = token {
            if matches!(
                cur_url.host_str().map(|h| h.to_ascii_lowercase()).as_deref(),
                Some("api.github.com" | "github.com")
            ) {
                req = req.header(AUTHORIZATION, format!("Bearer {tok}"));
            }
        }
        let resp = req
            .send()
            .await
            .map_err(|e| format!("request to {} failed: {e}", cur_url.as_str()))?;
        if resp.status().is_redirection() && resp.status() != StatusCode::NOT_MODIFIED {
            if hops >= MAX_REDIRECTS {
                return Err("too many redirects while fetching update".to_string());
            }
            let Some(loc) = resp.headers().get(LOCATION).and_then(|v| v.to_str().ok()) else {
                return Err("redirect missing Location header".to_string());
            };
            cur_url = cur_url
                .join(loc)
                .map_err(|e| format!("invalid redirect '{loc}': {e}"))?;
            continue;
        }
        if !resp.status().is_success() {
            return Err(format!(
                "GitHub returned HTTP {} for {}",
                resp.status().as_u16(),
                cur_url.as_str()
            ));
        }
        return Ok(resp);
    }
    Err("too many redirects while fetching update".to_string())
}

async fn read_bounded_bytes(mut resp: reqwest::Response, max_bytes: usize) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    while let Some(chunk) = resp
        .chunk()
        .await
        .map_err(|e| format!("download read error: {e}"))?
    {
        if buf.len() + chunk.len() > max_bytes {
            return Err(format!("download exceeded safety cap ({max_bytes} bytes)"));
        }
        buf.extend_from_slice(&chunk);
    }
    Ok(buf)
}

async fn stream_download_to_file(
    mut resp: reqwest::Response,
    dst: &Path,
    max_bytes: usize,
) -> Result<usize, String> {
    let mut file = File::create(dst)
        .map_err(|e| format!("failed to create temp file '{}': {e}", dst.display()))?;
    let mut total = 0usize;
    loop {
        let chunk = match resp.chunk().await {
            Ok(Some(c)) => c,
            Ok(None) => break,
            Err(e) => {
                // Never leave a partial `fastsh.exe.tmp.<pid>` behind on a dropped connection.
                drop(file);
                let _ = fs::remove_file(dst);
                return Err(format!("download read error: {e}"));
            }
        };
        total += chunk.len();
        if total > max_bytes {
            drop(file);
            let _ = fs::remove_file(dst);
            return Err(format!("download exceeded safety cap ({max_bytes} bytes)"));
        }
        if let Err(e) = file.write_all(&chunk) {
            drop(file);
            let _ = fs::remove_file(dst);
            return Err(format!("failed writing temp file '{}': {e}", dst.display()));
        }
    }
    if let Err(e) = file.sync_all() {
        drop(file);
        let _ = fs::remove_file(dst);
        return Err(format!("failed flushing temp file '{}': {e}", dst.display()));
    }
    Ok(total)
}

fn replace_exe_atomic(tmp_exe: &Path, target_exe: &Path) -> Result<(), String> {
    let pid = std::process::id();
    let old_exe = target_exe.with_extension(format!("exe.old.{pid}"));
    let _ = fs::remove_file(&old_exe);

    let moved_old = if target_exe.exists() {
        if let Err(e) = fs::rename(target_exe, &old_exe) {
            return Err(format!(
                "failed to rotate existing binary '{}': {e}",
                target_exe.display()
            ));
        }
        true
    } else {
        false
    };

    if let Err(e) = fs::rename(tmp_exe, target_exe) {
        if moved_old {
            let _ = fs::rename(&old_exe, target_exe);
        }
        return Err(format!(
            "failed to install new binary '{}': {e}",
            target_exe.display()
        ));
    }

    if moved_old {
        let _ = fs::remove_file(&old_exe);
    }
    Ok(())
}

/// Self-update ships Windows release assets only; other platforms build from source.
#[cfg(not(windows))]
pub async fn run_update(_check_only: bool) -> Result<String, String> {
    Err("fastsh update is Windows-only; on macOS run `cargo build --release` and then `fastsh install` again".to_string())
}

#[cfg(windows)]
pub async fn run_update(check_only: bool) -> Result<String, String> {
    let current_str = env!("CARGO_PKG_VERSION");
    let current_ver = parse_semver(current_str)
        .ok_or_else(|| format!("invalid current package version '{current_str}'"))?;
    let exe_path = std::env::current_exe()
        .map_err(|e| format!("failed to locate current fastsh executable: {e}"))?;
    // `--check` and package-managed binaries never touch files next to the executable.
    let updatable = check_updatable_exe_path(&exe_path);
    if !check_only && updatable.is_ok() {
        cleanup_stale_exe_artifacts(&exe_path);
    }

    let asset_name = current_asset_name()?;

    let rel_resp = pinned_get(
        RELEASES_LATEST_URL,
        "application/vnd.github+json",
        true,
    )
    .await?;
    let rel_bytes = read_bounded_bytes(rel_resp, MAX_METADATA_BYTES).await?;
    let release: GithubRelease = serde_json::from_slice(&rel_bytes)
        .map_err(|e| format!("failed to parse GitHub release metadata: {e}"))?;

    let latest_ver = parse_semver(&release.tag_name).ok_or_else(|| {
        format!(
            "latest release tag '{}' is not a stable semver version",
            release.tag_name
        )
    })?;
    let latest_clean = release.tag_name.trim().trim_start_matches('v');

    if latest_ver <= current_ver {
        return Ok(format!(
            "fastsh v{current_str} is already up to date (latest: v{latest_clean}).\n"
        ));
    }

    if check_only {
        let link = if release.html_url.is_empty() {
            format!("https://github.com/QwinkleTee/fastsh/releases/tag/{}", release.tag_name)
        } else {
            release.html_url
        };
        return Ok(format!(
            "Update available: fastsh v{current_str} -> v{latest_clean}\nRelease: {link}\nRun `fastsh update` to download, verify SHA-256, and replace the binary.\n"
        ));
    }

    updatable?;

    let sums_asset = release
        .assets
        .iter()
        .find(|a| a.name.eq_ignore_ascii_case("SHA256SUMS.txt"))
        .ok_or_else(|| {
            format!(
                "release {} is missing required SHA256SUMS.txt — refusing unverified update",
                release.tag_name
            )
        })?;
    let bin_asset = release
        .assets
        .iter()
        .find(|a| a.name.eq_ignore_ascii_case(asset_name))
        .ok_or_else(|| {
            format!(
                "release {} does not include asset '{asset_name}'",
                release.tag_name
            )
        })?;

    let sums_resp = pinned_get(&sums_asset.browser_download_url, "text/plain", false).await?;
    let sums_bytes = read_bounded_bytes(sums_resp, MAX_METADATA_BYTES).await?;
    let sums_text = String::from_utf8(sums_bytes)
        .map_err(|_| "SHA256SUMS.txt is not valid UTF-8".to_string())?;
    let expected_sha = parse_sha256_for_asset(&sums_text, asset_name)?;

    let tmp_exe: PathBuf = exe_path.with_extension(format!("exe.tmp.{}", std::process::id()));
    let _ = fs::remove_file(&tmp_exe);

    let bin_resp = pinned_get(
        &bin_asset.browser_download_url,
        "application/octet-stream",
        false,
    )
    .await?;
    let dl_bytes = stream_download_to_file(bin_resp, &tmp_exe, MAX_BINARY_BYTES).await?;

    let actual_sha = match hash_ops::sha256_file(&tmp_exe) {
        Ok(h) => h,
        Err(e) => {
            let _ = fs::remove_file(&tmp_exe);
            return Err(format!("failed to hash downloaded binary: {e}"));
        }
    };
    if !actual_sha.eq_ignore_ascii_case(&expected_sha) {
        let _ = fs::remove_file(&tmp_exe);
        return Err(format!(
            "SHA-256 verification failed for {asset_name} (expected {expected_sha}, got {actual_sha}) — aborted without modifying {}",
            exe_path.display()
        ));
    }

    if let Err(e) = replace_exe_atomic(&tmp_exe, &exe_path) {
        let _ = fs::remove_file(&tmp_exe);
        return Err(e);
    }
    cleanup_stale_exe_artifacts(&exe_path);

    Ok(format!(
        "Updated fastsh v{current_str} -> v{latest_clean} ({dl_bytes} bytes, SHA-256 verified: {actual_sha})\nBinary: {}\nNote: restart any running MCP clients/sessions to load the updated binary.\n",
        exe_path.display()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semver_pinned_hosts_sha256sums_and_managed_paths() {
        assert_eq!(parse_semver("v1.4.2"), Some((1, 4, 2)));
        assert_eq!(parse_semver("1.5.0"), Some((1, 5, 0)));
        assert!(parse_semver("v1.5.0") > parse_semver("v1.4.2"));
        assert_eq!(parse_semver("v1.5.0-rc.1"), None);

        assert!(is_pinned_github_url(&Url::parse(RELEASES_LATEST_URL).unwrap()));
        assert!(is_pinned_github_url(
            &Url::parse("https://release-assets.githubusercontent.com/fastsh.exe").unwrap()
        ));
        assert!(!is_pinned_github_url(
            &Url::parse("http://api.github.com/repos/QwinkleTee/fastsh/releases/latest").unwrap()
        ));
        assert!(!is_pinned_github_url(
            &Url::parse("https://evil.example.com/fastsh.exe").unwrap()
        ));

        let sha_good = "a".repeat(64);
        let sums = format!(
            "{sha_good}  fastsh-windows-x86_64.exe\n{}  fastsh-windows-arm64.exe\n",
            "b".repeat(64)
        );
        assert_eq!(
            parse_sha256_for_asset(&sums, "fastsh-windows-x86_64.exe").unwrap(),
            sha_good
        );
        assert!(parse_sha256_for_asset(&sums, "missing.exe").is_err());

        assert!(check_updatable_exe_path(Path::new(r"C:\repo\target\release\fastsh.exe")).is_err());
        assert!(check_updatable_exe_path(Path::new(r"C:\Users\u\scoop\apps\fastsh\fastsh.exe")).is_err());
        assert!(check_updatable_exe_path(Path::new(r"C:\Users\u\AppData\Local\Microsoft\WindowsApps\fastsh.exe")).is_err());
        assert!(check_updatable_exe_path(Path::new(r"C:\Users\u\AppData\Local\fastsh\fastsh.exe")).is_ok());
    }

    #[test]
    fn replace_exe_atomic_swaps_and_cleans_stale_artifacts() {
        let dir = std::env::temp_dir().join(format!("fastsh_update_swap_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let target = dir.join("fastsh.exe");
        let tmp = dir.join("fastsh.exe.tmp.999");
        let stale_old = dir.join("fastsh.exe.old.123");
        let keep_backup = dir.join("fastsh.exe.old.backup");
        let keep_binary = dir.join("fastsh.exe.tmp.fastsh.exe");
        let keep_other = dir.join("other.txt");
        fs::write(&target, b"old_bin").unwrap();
        fs::write(&tmp, b"new_bin").unwrap();
        fs::write(&stale_old, b"stale").unwrap();
        fs::write(&keep_backup, b"backup").unwrap();
        fs::write(&keep_binary, b"binary").unwrap();
        fs::write(&keep_other, b"keep").unwrap();

        replace_exe_atomic(&tmp, &target).unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"new_bin");
        assert!(!tmp.exists());

        cleanup_stale_exe_artifacts(&target);
        assert!(!stale_old.exists(), "stale .old.* artifact must be swept");
        assert!(
            keep_backup.exists() && keep_binary.exists(),
            "only PID suffixes belong to fastsh"
        );
        assert!(keep_other.exists(), "unrelated files must remain untouched");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_sha256_for_asset_strips_utf8_bom() {
        let hex = "a".repeat(64);
        let sums = format!("\u{FEFF}{hex}  fastsh-windows-x86_64.exe\n");
        assert_eq!(
            parse_sha256_for_asset(&sums, "fastsh-windows-x86_64.exe").unwrap(),
            hex
        );
    }

    #[cfg(windows)]
    #[test]
    fn managed_install_normalizes_dot_components_issue121() {
        for (path, expected) in [
            (r"D:\scoop\.\apps\fastsh\current\fastsh.exe", Some(ManagedInstallKind::Scoop)),
            (r"D:\WinGet\.\Links\fastsh.exe", Some(ManagedInstallKind::WingetOrMsix)),
            (r"D:\scoop\apps\..\tools\fastsh.exe", None),
            (r"D:\scoop\apps\demo\target\.\release\fastsh.exe", None),
        ] {
            assert_eq!(detect_managed_install_kind(Path::new(path)), expected, "{path}");
        }
        assert!(check_updatable_exe_path(Path::new(r"D:\repo\target\.\release\fastsh.exe")).is_err());
    }

    #[cfg(windows)]
    #[test]
    fn managed_install_detection_uses_package_layout_issue121() {
        let custom = Path::new(r"D:/My Apps/");
        assert!(under_scoop_root(r"d:\my apps\apps\fastsh\current\fastsh.exe", custom));
        assert!(!under_scoop_root(r"d:\my apps2\apps\fastsh\current\fastsh.exe", custom));
        assert!(!under_scoop_root(r"d:\my apps\apps\fastsh.exe", Path::new("relative")));
        for dev in [
            r"D:\src\scoop\fastsh\target\release\fastsh.exe",
            r"D:\src\winget\fastsh\target\debug\fastsh.exe",
            r"D:\src\scoop\experiments\fastsh.exe",
        ] {
            assert_eq!(detect_managed_install_kind(Path::new(dev)), None, "{dev}");
            assert!(check_updatable_exe_path(Path::new(dev)).is_err(), "{dev}");
        }
        for managed in [r"D:/SCOOP/apps/fastsh/current/fastsh.exe", r"D:\scoop\shims\fastsh.exe"] {
            assert_eq!(
                detect_managed_install_kind(Path::new(managed)),
                Some(ManagedInstallKind::Scoop),
                "{managed}"
            );
        }
        for managed in [
            r"D:\WinGet\Packages\fastsh\fastsh.exe",
            r"D:\Microsoft\WinGet\Links\fastsh.exe",
            r"D:\Microsoft\WindowsApps\fastsh.exe",
        ] {
            assert_eq!(
                detect_managed_install_kind(Path::new(managed)),
                Some(ManagedInstallKind::WingetOrMsix),
                "{managed}"
            );
        }
        assert_eq!(ManagedInstallKind::Scoop.label(), "Scoop");
        assert_eq!(ManagedInstallKind::WingetOrMsix.label(), "winget/MSIX");
    }
}
