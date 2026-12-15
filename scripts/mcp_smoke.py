#!/usr/bin/env python3
"""Live MCP smoke test for a fastsh binary (python3 standard library only).

Usage: python3 scripts/mcp_smoke.py BIN
Starts `BIN mcp`, then checks initialize, tools/list, run, run_batch and a cat session.
"""
import json
import queue
import re
import subprocess
import sys
import threading

TIMEOUT_S = 10


def main(binary: str) -> None:
    proc = subprocess.Popen(
        [binary, "mcp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
    )
    lines: "queue.Queue[str]" = queue.Queue()
    threading.Thread(target=lambda: [lines.put(l) for l in proc.stdout], daemon=True).start()
    next_id = [0]

    def send(msg: dict) -> None:
        proc.stdin.write(json.dumps(msg) + "\n")
        proc.stdin.flush()

    def call(method: str, params: dict) -> dict:
        next_id[0] += 1
        send({"jsonrpc": "2.0", "id": next_id[0], "method": method, "params": params})
        while True:
            try:
                resp = json.loads(lines.get(timeout=TIMEOUT_S))
            except queue.Empty:
                raise SystemExit(f"FAIL: no reply to {method} within {TIMEOUT_S}s")
            if resp.get("id") == next_id[0]:
                if "error" in resp:
                    raise SystemExit(f"FAIL: {method} returned {resp['error']}")
                return resp["result"]

    def tool(name: str, args: dict) -> str:
        result = call("tools/call", {"name": name, "arguments": args})
        text = "".join(c.get("text", "") for c in result.get("content", []))
        if result.get("isError"):
            raise SystemExit(f"FAIL: {name} {args} is an error: {text}")
        return text

    try:
        call("initialize", {
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": {"name": "mcp-smoke", "version": "1"},
        })
        send({"jsonrpc": "2.0", "method": "notifications/initialized"})

        names = sorted(t["name"] for t in call("tools/list", {})["tools"])
        assert names == ["run", "run_batch", "session"], names

        out = tool("run", {"cmd": "echo ok"})
        assert re.search(r"^ok$", out, re.M), out

        out = tool("run_batch", {"cmds": ["echo batch_a", "echo batch_b"]})
        assert "batch_a" in out and "batch_b" in out, out

        out = tool("session", {"action": "start", "cmd": "cat"})
        m = re.search(r"session (\S+) started", out)
        assert m, out
        sid = m.group(1)
        out = tool("session", {"action": "write", "id": sid, "input": "hi_session\n",
                               "wait_for": "hi_session", "timeout_ms": 5000})
        assert "hi_session" in out, out
        out = tool("session", {"action": "kill", "id": sid})
        assert "killed" in out, out
        print("mcp smoke: ok")
    finally:
        proc.kill()
        proc.wait(timeout=TIMEOUT_S)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: mcp_smoke.py BIN")
    main(sys.argv[1])
