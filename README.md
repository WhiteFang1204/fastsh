# fastsh

**Run AI coding agents on Windows at Linux speed — in one standalone `.exe`.**

---

## Why AI Agents Are Slow on Windows

AI coding agents are significantly slower on Windows than on Linux for two direct technical reasons:

1. **Every command starts a new shell process.** Each tool call launches a new PowerShell or Git Bash process from scratch. OS process creation, Windows Defender scanning, and shell startup add **~150 ms+** of delay before any command executes, repeated for every single command.
2. **Agents keep waiting after a command finishes.** Even when a command completes in milliseconds, if a spawned background process leaves stdout or stderr open, the agent does not receive an EOF signal. It waits until the shell hits its maximum timeout and closes (`25–60 s`).

## How `fastsh` Fixes These Problems

Instead of spawning a new Windows shell for every tool call, your AI agent sends its commands to a single already-running program: **`fastsh`**. Because `fastsh` stays open from the start, per-command shell startup is eliminated completely, and the agent is notified the instant each command finishes with its output ready — eliminating `25–60 s` pipe-hang stalls and seconds of repeated startup delay per task.

- **59 built-in commands provided:** Common developer tools (`rg`, `fd`, `awk`, `jq`, `sed`, `diff`, `outline`, `slice`, `date`, `hostname`, `whoami`, `printenv`, `time`, `fetch`, …) execute directly inside `fastsh` with a live-invalidated **64 MB RAM cache** — zero child processes spawned. For example, `outline --match 'fn run_' src` lists matching Rust function declarations with their paths and line numbers.
- **Instant command/tool completion:** As soon as a command exits, `fastsh` returns its output to the agent immediately. If an external command leaves background child pipes open, `fastsh` closes those handles after **150 ms** instead of waiting out a `25–60 s` timeout.
- **Parallel batch execution:** Agents can send **10–15 independent commands in a single `run_batch` call**, returning all results together instead of spawning a shell per command and avoiding extra LLM round-trips.
- **Lower cost per task with `smart_digest`:** Suppose an agent only needs Chapter 6 of a research paper. Stock web fetches pull the entire page, exceed the inline cutoff (`10 KB` in Antigravity), write to a temp output file, and force the agent to read through it across multiple follow-up calls. `fastsh` returns a compact structural map under `8.8 KB` inline so the agent reads the exact section it needs directly.

![Antigravity and Claude Code side-by-side comparison with fastsh](docs/showcase.gif)

*Recorded side-by-side runs of the same 22-check Windows 11 benchmark, sped up to ~10 s: Antigravity drops from 61.5 s to 28.7 s wall time (38.0 s → 2.0 s tools), and the Claude Code app drops from 32.7 s to 19.6 s wall time (12.5 s → 0.72 s tools).*

---

## It's.. Really Really Fast. Take a look at the benchmarks.

### 1. Command & Microprocess Speed (up to ~3,730× faster)

![fastsh v1.4 vs stock Windows PowerShell 5.1 — 50 micro-commands in slow-mo and 1x real time](docs/benchmark-micro-50.gif)

*50 mixed micro-commands (`echo`, `pwd`, `basename`, `dirname`, `test`, `true`, `hostname`, `whoami`, `date`, `$(( ))` × 5): Stock PowerShell 5.1 runs first at `1×` real time (`6.34 s` total, `126.7 ms/cmd` avg), then `fastsh` sweeps all 50 built-ins in **`1.70 ms`** (`0.034 ms/cmd` avg, shown in `2,000×` slow-mo → **`~3,730× faster`**; `8.03 ms` / `789×` across 50 separate sequential MCP `run` calls).*

![fastsh v1.4 vs stock Windows PowerShell 5.1 — 6 real-world workloads live benchmark](docs/benchmark-v1.4.gif)

*Live Windows 11 run across 6 real-world workloads (`7,134`-file `django/django`, `60k`-line logs, `outline --match`, and `worker_boot.py`): **`176×` faster** overall (`40.12 s → 228 ms`, `100×` excluding the `25 s` pipe stall), up to **`1,048×`** on warm cached repo search.*

| Workload | Stock Windows | `fastsh` | Speedup |
| --- | ---: | ---: | --- |
| Tiny command (`echo ok`, median of 5) | `106.5 ms` *(PowerShell 5.1)* | **`0.03 ms`** | **`~3,500× faster`** |
| 60k-line log analytics (`awk`, 24 files) | Python subprocess | **`28.5 ms`** (`25.9 ms` warm) | Zero interpreter startup |
| Multi-pattern search (`7,134` files, `rg --counts`) | 6 separate passes | **`99.5 ms`** (`6.6 ms` warm) | Single walk (`~15×` faster warm in RAM cache) |
| 6× parallel `rg` (`7,134` files, `run_batch`) | 6 shell spawns | **`107.4 ms → 7.5 ms`** | **~14× warm cache speedup** (zero-syscall hits) |
| Orphaned background-child pipe stall | `25 s – 60 s` pipe-EOF stall | **`75–99 ms`** (`241 ms` in 8-job batch) | **Zero hangs** (IOCP + 150 ms pipe close) |

### 2. Real AI Agent Speedups & Lower API Cost

Identical 22-check Windows 11 workload (`django/django` inventory + symbol counts, 60k log analytics, orphaned background-child pipe stall, and 8 live Rust doc fetches):

| Agent | Wall Time | Tool Exec Time | Calls / Turns | Savings |
| --- | ---: | ---: | ---: | --- |
| **Antigravity IDE** | `61.5 s →` **`20.9 s`** (**2.9×**) | `38.0 s →` **`1.0 s`** (**38×**) | `12 calls →` **`1 batch`** | `4.1 KB` inline payload (zero spill) |
| **Claude Code CLI** | `39.1 s →` **`21.3 s`** (**1.8×**) | `25.2 s →` **`0.75 s`** (**34×**) | `11 calls →` **`2 calls`** | **`$0.43 → $0.22` (`-48%` API spend)** |
| **Claude Desktop** | `31.6 s →` **`18.9 s`** (**1.7×**) | `12.6 s →` **`0.72 s`** (**18×**) | `5 turns →` **`3 turns`** | `-40%` wall time |

See [`BENCHMARKS.md`](BENCHMARKS.md) for reproducible commands, recorded video runs, and footnotes.

---

## Built-In Utilities That Reduce Context & API Cost

- **Smart web & output distillation (`< 8.8 KB` inline):** Instead of dumping `150 KB` HTML pages or build logs into context — or spilling past Antigravity's `10 KB` inline cutoff — `fastsh` distills output into a compact line-numbered structural map (`L...`) and caches web pages locally for 1 hour so agents retrieve exact answers via `--query`, `--section`, `--find`, or `--lines A-B` in milliseconds.

| Target | Raw Size | Distilled Output | Compression | Warm Lookup & Recall |
| --- | ---: | ---: | ---: | --- |
| 4-site parallel batch | `402.8 KB` | **`7,387 B`** inline | **54.5×** | `10.8 ms` warm batch; all 4 fit inline |
| Rust `std::String` docs | `146.8 KB` | **`2,472 B`** | **59.4×** | `2 ms` warm map (`6.7 ms` MCP RPC) |
| arXiv HTML paper | `132.5 KB` | **`8,375 B`** | **15.8×** | `1 ms` warm map; **4/4** buried facts vs `0/4` blind head+tail |

- **Strictly 3 MCP tools (`run`, `run_batch`, `session`):** Zero `anyOf` / `oneOf` schema bloat across all 23 supported MCP clients (Antigravity, Claude Code, Claude Desktop, Cursor, Devin, Windsurf, Codex CLI, ZCode, DSH, Grok, Hermes, OpenCode, Muse, Oh-My-Pi, Pi, OpenClaw, MiniMax Code, Kimi Code, Copilot CLI, CodeBuddy (incl. WorkBuddy Code), Qoder CLI, Strata, and AtomCode), with `_meta: {"anthropic/alwaysLoad": true}` so Claude Code Tool Search keeps all 3 tools eagerly loaded. Batching commands into `run_batch` eliminates repeated multi-turn prompt replay overhead — where most of the **~48%** API cost reduction comes from.
- **100% local savings dashboard (`fastsh ui` / `fastsh stats`):** Press `Win` and search `fastsh`, double-click `fastsh.exe`, or run `fastsh ui` to inspect time saved, estimated money saved (`Gemini` / `Claude` / `ChatGPT` + `K tok / turn`), context trimmed, and categorized command traces strictly on `127.0.0.1` — zero outbound telemetry, zero raw commands stored:

![fastsh local dashboard — sample multi-week usage view](docs/dashboard.png)

*Sample dashboard view illustrating ~3 weeks of multi-project local usage.*

---

## 5-Second Install (Previewable & Reversible)

Download `fastsh-windows-x86_64.exe` (Intel/AMD) or `fastsh-windows-arm64.exe` (Snapdragon / Windows on ARM) from [GitHub Releases](../../releases), verify `SHA256SUMS.txt`, and run:

```powershell
Get-FileHash .\fastsh-windows-x86_64.exe -Algorithm SHA256
.\fastsh-windows-x86_64.exe install --dry-run
.\fastsh-windows-x86_64.exe install --with-rules
```

Restart your agent (or reload MCP servers), then run `fastsh doctor` to benchmark your own PC in 1 second.

- **Works with 23 AI clients:** Antigravity, Claude Code, Claude Desktop, Cursor, Devin, Windsurf, Codex CLI, ZCode, DSH, Grok, Hermes, OpenCode, Muse, Oh-My-Pi, Pi, OpenClaw, MiniMax Code, Kimi Code, Copilot CLI, CodeBuddy (incl. WorkBuddy Code), Qoder CLI, Strata, and AtomCode (saves `.fastsh.bak` backups, preserves JSONC comments, leaves existing MCP servers untouched, resolves physical paths across MSIX virtualization, discovers all DSH profiles including `desktop`/`web`/`tui`/`headless` or targets one via `DSH_PROFILE` / `--profile <name>`, and adds a Windows Start Menu shortcut; pass `--only <id,...>` to configure a subset).
- **Enforced by default (`--with-rules`):** Writes task-based usage and output-budget rules for Antigravity (`always_on`), Claude Code, Codex CLI, ZCode, DSH, Grok, Hermes, OpenCode, Oh-My-Pi, Pi, OpenClaw, MiniMax Code, Kimi Code, Copilot CLI, CodeBuddy (incl. WorkBuddy Code), Qoder CLI, Strata, and AtomCode — plus lightweight `PreToolUse` enforcement hooks/guards for Antigravity, Claude Code (`Bash|PowerShell`), ZCode, DSH, Oh-My-Pi, Pi, Strata, and AtomCode (`bash`) — gated strictly on `fastsh` MCP being detected and configured for that host (`--no-hooks` installs rules without hooks or `# allow-shell` guidance; add `# allow-shell` or set `FASTSH_DISABLE_HOOK=1` to bypass active hooks).
- **Clean CLI piping & `fetch` parity (`fastsh run`):** Writes command stdout verbatim to stdout and stderr to stderr — the timing footnote prints only to stderr in interactive terminals (suppress with `-q` / `--quiet` or `FASTSH_QUIET=1`), so redirects (`> file`) and pipelines (`| wc -l`) stay uncorrupted. Unpiped `fastsh run "fetch <url>"` returns the same compact structural map as MCP `run` (pass `--max-chars 0` for full distilled markdown, or `--raw` for the raw response without HTML-to-markdown or smart digest).
- **Non-UTF-8 Windows console & legacy-file safety:** Decodes valid UTF-8 zero-copy, automatically falls back to the active Windows console/OEM/CJK code page (CP936/CP932/CP949/CP950/IBM866/CP125x) for non-UTF-8 child stdout and built-in reads, honors `FASTSH_FALLBACK_ENCODING=<enc>` (or `none` to disable fallback and silence the encoding hint) across child processes, sessions, and built-ins (`cat`, `rg`, `slice`, `awk`, `sed`, `diff`, …), preserves raw bytes across pipes and redirects inside `fastsh` (e.g. `fastsh run "cat a > b"`) as well as binary stdout redirected from CLI `fastsh run` (while outer redirects of non-UTF-8 text emit decoded UTF-8), and prints a one-line stderr warning whenever non-binary text still requires lossy replacement.
- **Reversible & zero-trust:** `fastsh update [--check]` lets you explicitly check for and apply SHA-256-verified GitHub releases in place (never runs automatically), and `fastsh uninstall` cleanly removes MCP entries, rules, `fastsh` hooks, and the Start Menu shortcut. Prebuilt binaries compile on GitHub Actions (not yet Authenticode-signed, so SmartScreen may prompt once) — verify `SHA256SUMS.txt` or build locally in 3 lines:

```powershell
cargo test --locked
cargo build --release --locked
.\target\release\fastsh.exe doctor
```

## macOS (build from source)

`fastsh` also runs on macOS (Apple silicon and Intel): the MCP server (`run`, `run_batch`, `session`), the built-ins, `fetch`/`websearch`, `doctor`, `stats`, `ui`, and `install`/`uninstall` for Claude Code and Claude Desktop. There is no macOS release asset yet, so build it with Rust 1.88 or later:

```bash
cargo build --release --locked
./target/release/fastsh doctor
./target/release/fastsh install --only claude-code,claude-desktop --with-rules
```

`install` copies the binary to `~/Library/Application Support/fastsh/fastsh` and points both agents at that copy. Commands run under `/bin/sh` semantics: paths and environment names are case-sensitive, and only `/dev/null` is the null device (`NUL` is an ordinary file name).

Windows-only for now:

- `fastsh update` (rebuild from source, then run `fastsh install` again).
- The file cache and its directory watcher (every read goes to disk).
- The Start Menu shortcut, MSIX path resolution, and the WinINET proxy lookup (`HTTPS_PROXY`/`HTTP_PROXY` still apply).

Known limit: `fastsh` stops a command's helpers through its process group. A helper that calls `setsid()` leaves the group and can outlive the command. For `run`, `fastsh` still closes its pipes after 150 ms, so the call returns. A `session` keeps reading until that helper closes its pipes or you kill the session.

---

## Security Boundaries & Opt-Outs

- **`--root` / `FASTSH_ROOT` scope (built-in FS fence + `cwd`, not an OS sandbox):** `--root` restricts `fastsh` built-in file reads, writes, unlinks, redirects, globs, recursive `cp`/`rm`, `fetch -o`, and `cwd` inside the target directory (with eager symlink and NTFS junction canonicalization). It is **not** an OS process or network sandbox — external binaries (`git`, `cargo`, `node`, `python`, `powershell`, etc.) run under your normal Windows user token. Use a VM, container, or Windows Sandbox for untrusted code.
- **`fetch` SSRF & proxy policy (`LoopbackOnly` vs `Strict`):** Direct `fetch` honors `HTTPS_PROXY`/`HTTP_PROXY`/`NO_PROXY` and the Windows WinINET system proxy, permits `LoopbackOnly` targets (`127.0.0.1`, `localhost`, `[::1]`) plus explicit `FASTSH_SSRF_ALLOW_CIDRS` entries for corporate intranets while blocking cloud IMDS (`169.254.169.254`), RFC1918 private ranges, CGNAT, link-local, `.local`/`.internal`, reserved IPv4/IPv6 ranges, and fail-closed DNS errors. Any cross-origin redirect and all `websearch --fetch` calls enforce `Strict` mode, which blocks loopback targets as well.
- **`FASTSH_NO_BUILTIN` opt-out & safe external fallback:** When `--root` is not set, eligible read-only/POSIX built-ins (`rg`, `grep`, `fd`, `awk`, `jq`, `sed`, `diff`, `wc`, etc.) automatically fall back to the matching external `PATH` binary (with a stderr notice, while skipping Windows `System32` traps like MS-DOS `find.exe`/`sort.exe`) whenever an unsupported flag is passed (built-in `jq` also falls back, before reading any input, when its filter uses syntax outside the built-in subset such as `. as $x`, `reduce` or `$ENV`; `--arg`/`--argjson` run natively). Set `FASTSH_NO_BUILTIN=awk,jq` (or `1` / `*`) to bypass specific (or all) `fastsh` built-ins unconditionally. If `fastsh` returns `shell parse error`, fall back to the native shell.

---

## Go Deeper

- [`docs/AGENT_SETUP.md`](docs/AGENT_SETUP.md) — Manual MCP configs, drop-in rules, `--root` fences, and all environment variables
- [`BENCHMARKS.md`](BENCHMARKS.md) — Full benchmark methodology, raw numbers, and caveats
- [`SECURITY.md`](SECURITY.md) — Threat model, `--root` workspace guardrail, SSRF protection, and cache cleanup
- [`AGENTS.md`](AGENTS.md) / [`CONTRIBUTING.md`](CONTRIBUTING.md) — Architecture map, full built-in list, and contributor checks
- [`llms.txt`](llms.txt) — Compact machine-readable repo index
