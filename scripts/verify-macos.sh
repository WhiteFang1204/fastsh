#!/usr/bin/env bash
# Verifies a macOS fastsh build: doctor, helper reaping, live MCP, and install/uninstall
# into a fresh fixture HOME. Usage: bash scripts/verify-macos.sh target/release/fastsh
set -euo pipefail

BIN="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
HERE="$(cd "$(dirname "$0")" && pwd)"
FIXTURE_HOME="$(mktemp -d)"
trap 'rm -rf "$FIXTURE_HOME"' EXIT

SUPPORT="$FIXTURE_HOME/Library/Application Support"
mkdir -p "$SUPPORT/Claude"
echo '{}' > "$FIXTURE_HOME/.claude.json"
echo '{}' > "$SUPPORT/Claude/claude_desktop_config.json"

# A clean env, so the host's agent variables (CLAUDE_CONFIG_DIR, APPDATA, ...) do not leak in.
mkdir -p "$FIXTURE_HOME/tmp"
in_home() { env -i HOME="$FIXTURE_HOME" PATH="/usr/bin:/bin:/usr/sbin:/sbin" TMPDIR="$FIXTURE_HOME/tmp" FASTSH_NO_METRICS=1 "$@"; }
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== 1. doctor"
doctor="$(in_home "$BIN" doctor)"
grep -q 'macOS' <<<"$doctor" || fail "doctor output has no macOS line"
! grep -Eq 'Windows|ReFS' <<<"$doctor" || fail "doctor output mentions Windows or ReFS"

echo "== 2. a background helper does not hold the run open"
start=$(date +%s)
out="$(in_home "$BIN" run 'sleep 30 & echo done')"
elapsed=$(( $(date +%s) - start ))
grep -q '^done' <<<"$out" || fail "run printed: $out"
(( elapsed < 2 )) || fail "run took ${elapsed}s (limit 2s)"

echo "== 3. live MCP"
in_home python3 "$HERE/mcp_smoke.py" "$BIN"

echo "== 4. install and uninstall (Claude Code, Claude Desktop)"
in_home "$BIN" install --only claude-code,claude-desktop >/dev/null
installed="$SUPPORT/fastsh/fastsh"
[[ -x "$installed" ]] || fail "$installed is missing or not executable"
check_cfg() { # file, expect: "present" or "absent"
  python3 - "$1" "$2" "$installed" <<'PY'
import json, sys
path, expect, exe = sys.argv[1:4]
entry = json.load(open(path)).get("mcpServers", {}).get("fastsh")
if expect == "present":
    assert entry and entry.get("command") == exe, f"{path}: fastsh entry {entry!r}, want command {exe}"
else:
    assert entry is None, f"{path}: fastsh entry still present: {entry!r}"
PY
}
check_cfg "$FIXTURE_HOME/.claude.json" present
check_cfg "$SUPPORT/Claude/claude_desktop_config.json" present
in_home "$BIN" uninstall >/dev/null
check_cfg "$FIXTURE_HOME/.claude.json" absent
check_cfg "$SUPPORT/Claude/claude_desktop_config.json" absent

echo "verify-macos: all checks passed"
