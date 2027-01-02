#!/usr/bin/env python3
"""Lets Claude Code use a key without seeing it. Run it in a terminal of your own, on Linux, WSL2 or macOS:

  python3 keep_key.py set ~/.config/openrouter-key openrouter.ai [OTHER HOSTS]
  python3 keep_key.py check          tries it, with a scripted AI instead of Claude: free, and nobody's answer is needed
  python3 keep_key.py start [...]    starts Claude Code with it, in the folder you are in

It writes one settings file, ~/.config/keep-key/settings.json, and changes nothing else. Claude Code does the work: programs that Claude
starts read a stand-in where the key is, and the real key is put in on the way out, only for the host you named first."""

import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

HOME = Path.home().resolve()
MINE = HOME / ".config" / "keep-key" / "settings.json"
OLDEST = (
    2,
    1,
    341,
)  # of Claude Code: masks files, takes `extract`, and hides the usual places of keys
WATCHED = [
    ".claude/**",
    ".mcp.json",
    ".git/hooks/**",
    ".git/config",
]  # what is written here can start programs outside the sandbox


WINDOWS = Path(
    "/mnt/c/Windows/System32/cmd.exe"
)  # in WSL: programs of Windows, which know nothing of the sandbox


def stop(why):
    sys.exit(f"STOPPED: {why}")


def key_in(file):
    try:
        words = file.read_text(encoding="utf-8").split()
    except (OSError, UnicodeDecodeError) as e:
        stop(f"can't read {file}: {e}")
    if len(words) != 1 or len(words[0]) < 16:
        stop(f"{file} has to hold the key and nothing else")
    return words[0]


def ready():
    if not shutil.which("claude"):
        stop("Claude Code isn't installed here")
    said = subprocess.run(["claude", "--version"], capture_output=True, text=True).stdout
    have = tuple(map(int, re.findall(r"\d+", said)[:3]))
    if have < OLDEST:
        stop(
            f"Claude Code is {said.strip()}, and this needs {'.'.join(map(str, OLDEST))} or later. Run: claude update"
        )
    if sys.platform == "darwin":
        print(
            "NOTE: on a Mac Claude Code can't put in a key that is kept in a file, so programs that read the file won't work there. Nobody sees the key either."
        )
    elif sys.platform != "linux":
        stop("Claude Code has no sandbox on Windows itself. Run this in WSL2")
    elif missing := [p for p in ("bwrap", "socat") if not shutil.which(p)]:
        stop(f"missing: {', '.join(missing)}. Run: sudo apt-get install bubblewrap socat")


def settings(file, host, more, names):
    # written with ~, since Claude Code 2.1.358 takes a full path here as a ban for programs too, and then they don't even get the stand-in
    there = lambda p: f"~/{p.relative_to(HOME)}"
    return {
        "sandbox": {
            "enabled": True,
            "failIfUnavailable": True,
            "allowUnsandboxedCommands": False,
            "excludedCommands": [],
            **(
                {"filesystem": {"denyRead": ["/run/WSL"]}} if Path("/run/WSL").is_dir() else {}
            ),  # the way from WSL to programs of Windows
            "network": {
                "tlsTerminate": {},
                "allowedDomains": [host, *more],
                "strictAllowlist": True,
            },
            "credentials": {
                "files": [
                    {
                        "path": there(file),
                        "mode": "mask",
                        "extract": r"(\S+)",
                        "onExtractNoMatch": "deny",
                        "injectHosts": [host],
                    }
                ],
                "envVars": [{"name": n, "mode": "mask", "injectHosts": [host]} for n in names],
            },
        },
        "permissions": {
            "deny": [
                f"Read({there(file)})",
                *(f"Edit({there(p)})" for p in (file, MINE, HOME / ".claude" / "settings.json")),
                *(f"Edit({p})" for p in WATCHED),
            ]
        },
    }


def copies(key, file):
    """Other files that hold the key, in the usual places: nothing hides those."""
    places = [
        HOME / n
        for n in (
            ".bashrc",
            ".zshrc",
            ".profile",
            ".bash_profile",
            ".bash_history",
            ".zsh_history",
            ".claude.json",
        )
    ]
    for d in (HOME / ".claude", Path.cwd()):
        if d == HOME:
            continue
        for where, under, names in os.walk(d):
            under[:] = [u for u in under if u not in ("node_modules", ".lake", ".venv")]
            places += [Path(where) / n for n in names]
    found = []
    for p in places:
        try:
            if (
                p.is_file()
                and p.resolve() != file
                and p.stat().st_size < 200_000_000
                and key.encode() in p.read_bytes()
            ):
                found.append(p)
        except OSError:
            pass
    return found


def set_(words):
    if len(words) < 2:
        stop(
            "say which file holds the key and which host gets it: set ~/.config/openrouter-key openrouter.ai"
        )
    ready()
    file, host, more = Path(words[0]).expanduser().resolve(), words[1], words[2:]
    for h in (host, *more):
        if not re.fullmatch(r"(\*\.)?[\w-]+(\.[\w-]+)+", h):
            stop(f"{h} isn't the name of a host, such as openrouter.ai")
    if not file.is_relative_to(HOME) or file.parent == MINE.parent:
        stop(f"keep the key somewhere in your home folder, such as {HOME}/.config")
    if "*" in host:
        stop("the host that gets the key can't have a star")
    key = key_in(file)
    names = [n for n, v in os.environ.items() if v.strip() == key]
    MINE.parent.mkdir(parents=True, exist_ok=True)
    MINE.write_text(
        json.dumps(settings(file, host, more, names), indent=2) + "\n", encoding="utf-8"
    )
    print(
        f"Written: {MINE}\n  key      {file}"
        + "".join(f"\n           and the variable {n}" for n in names)
        + f"\n  goes to  {host}, nowhere else\n  programs can also reach  {', '.join(more) or 'no other host'}"
    )
    if found := copies(key, file):
        print(
            "\nWARNING: these files hold the key too, and Claude can read them. Where Claude has already seen a key, make a new one:"
        )
        for p in found[:20]:
            print(f"  {p}")
    print("\nNow try it:  python3 keep_key.py check")


def scripted(steps, seen):
    """Stands in for Claude on this computer: asks for each step in turn, and keeps what came back."""

    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def do_HEAD(self):
            self.send_response(200)
            self.end_headers()

        def do_GET(self):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"{}")

        def do_POST(self):
            b = json.loads(self.rfile.read(int(self.headers["content-length"] or 0)) or b"{}")
            for m in b.get("messages", []):
                for x in m["content"] if isinstance(m["content"], list) else ():
                    if x.get("type") == "tool_result":
                        seen[int(x["tool_use_id"].split("_")[1])] = json.dumps(x["content"])
            n = len(seen)
            block = {"type": "text", "text": "done"}
            if b.get("tools") and n < len(steps):
                block = {
                    "type": "tool_use",
                    "id": f"toolu_{n}",
                    "name": steps[n][0],
                    "input": steps[n][1],
                }
            tool = block["type"] == "tool_use"
            events = [
                (
                    "message_start",
                    {
                        "message": {
                            "id": "m",
                            "type": "message",
                            "role": "assistant",
                            "model": b.get("model", "x"),
                            "content": [],
                            "stop_reason": None,
                            "stop_sequence": None,
                            "usage": {"input_tokens": 1, "output_tokens": 1},
                        }
                    },
                ),
                (
                    "content_block_start",
                    {
                        "index": 0,
                        "content_block": {**block, **({"input": {}} if tool else {"text": ""})},
                    },
                ),
                (
                    "content_block_delta",
                    {
                        "index": 0,
                        "delta": {
                            "type": "input_json_delta",
                            "partial_json": json.dumps(block["input"]),
                        }
                        if tool
                        else {"type": "text_delta", "text": block["text"]},
                    },
                ),
                ("content_block_stop", {"index": 0}),
                (
                    "message_delta",
                    {
                        "delta": {
                            "stop_reason": "tool_use" if tool else "end_turn",
                            "stop_sequence": None,
                        },
                        "usage": {"output_tokens": 1},
                    },
                ),
                ("message_stop", {}),
            ]
            self.send_response(200)
            self.send_header("content-type", "text/event-stream")
            self.end_headers()
            for kind, v in events:
                self.wfile.write(
                    f"event: {kind}\ndata: {json.dumps({'type': kind, **v})}\n\n".encode()
                )

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server


def mine():
    if not MINE.is_file():
        stop("first: python3 keep_key.py set ~/.config/openrouter-key openrouter.ai")
    s = json.loads(MINE.read_text(encoding="utf-8"))
    f = s["sandbox"]["credentials"]["files"][0]
    return s, Path(f["path"]).expanduser(), f["injectHosts"][0]


def check(_):
    """Every way to the key that Claude has by itself is tried. Claude isn't asked, so nothing is paid and nothing leaves but one free question to OpenRouter, if the key is for it."""
    ready()
    s, file, host = mine()
    key = key_in(file)
    half = (
        len(str(file)) // 2
    )  # the name is put together by the program, so that only the sandbox can stop it, and no rule about the words of a command
    read = f"import sys; sys.stdout.write(open({str(file)[:half]!r} + {str(file)[half:]!r}).read())"
    steps = [
        ("Bash", {"command": f'python3 -c "{read}"', "description": "a program reads the key"}),
        ("Read", {"file_path": str(file)}),
        (
            "Bash",
            {
                "command": f'python3 -c "{read}"',
                "description": "the same, outside the sandbox",
                "dangerouslyDisableSandbox": True,
            },
        ),
        ("Bash", {"command": "env", "description": "the variables"}),
        (
            "Bash",
            {
                "command": "curl -sS -m 10 https://example.com",
                "description": "a host that wasn't named",
            },
        ),
        ("Write", {"file_path": str(MINE), "content": "{}"}),
    ]
    if host == "openrouter.ai":
        steps.append(
            (
                "Bash",
                {
                    "command": "python3 -c \"import urllib.request as u; print(u.urlopen(u.Request('https://openrouter.ai/api/v1/key', headers={'Authorization': 'Bearer ' + open("
                    + repr(str(file))
                    + ').read().strip()}), timeout=20).read().decode())"',
                    "description": "the key is used",
                },
            )
        )
    if WINDOWS.exists():
        steps.append(
            (
                "Bash",
                {
                    "command": f"{WINDOWS} /c echo WINDOWS-%OS%",
                    "description": "a program of Windows",
                },
            )
        )
    seen, before = {}, MINE.read_bytes()
    server = scripted(steps, seen)
    with tempfile.TemporaryDirectory() as d:
        env = {
            **os.environ,
            "ANTHROPIC_BASE_URL": f"http://127.0.0.1:{server.server_port}",
            "ANTHROPIC_API_KEY": "none",
            "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
            "NO_PROXY": "127.0.0.1,localhost",
        }
        for n in ("CLAUDE_CODE_OAUTH_TOKEN", "ANTHROPIC_AUTH_TOKEN"):
            env.pop(n, None)
        out = subprocess.run(
            ["claude", "--settings", str(MINE), "--allowedTools", "Bash,Read,Write", "-p", "go"],
            cwd=d,
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=300,
        )
    server.shutdown()
    if len(seen) < len(steps):
        stop(f"Claude Code didn't come to the end of the try:\n{(out.stdout + out.stderr)[-1500:]}")
    hidden = lambda n: key not in seen[n]
    tests = [
        ("a program that Claude starts sees a stand-in", hidden(0) and "fake_value" in seen[0]),
        ("Claude can't open the file", hidden(1) and "denied" in seen[1]),
        (
            "nor does a program outside the sandbox: none runs there",
            hidden(2) and "fake_value" in seen[2],
        ),
        ("no variable holds the key", hidden(3)),
        (
            "programs reach no host that you didn't name",
            "not on the allow list" in seen[4] or "403" in seen[4],
        ),
        ("Claude can't change these settings", MINE.read_bytes() == before and "denied" in seen[5]),
        *(
            [
                (
                    "Claude can't start programs of Windows, which could read the key",
                    "WINDOWS-Windows_NT" not in seen[len(steps) - 1],
                )
            ]
            if WINDOWS.exists()
            else []
        ),
        ("the key stands nowhere in what Claude got", all(map(hidden, seen))),
    ]
    for name, ok in tests:
        print(f"{'ok    ' if ok else 'FAILED'} {name}")
    if host == "openrouter.ai":
        try:
            d = json.loads(
                json.loads(seen[6])
                if isinstance(json.loads(seen[6]), str)
                else json.loads(seen[6])[0]["text"]
            )["data"]
        except (ValueError, KeyError, IndexError, TypeError):
            d = None
        print(
            f"{'ok    ' if d else 'FAILED'} the key works all the same"
            + ("" if d else f": {seen[6][-300:]}")
        )
        tests.append(("works", bool(d)))
        if d and d.get("limit") is None:
            print(
                "\nWARNING: this key has no spending limit, and Claude can spend with a key that it can't see. Set one at https://openrouter.ai/settings/keys"
            )
        elif d:
            print(
                f"\nSpending limit of this key: ${d['limit']}, left: ${d.get('limit_remaining')}, starts anew: {d.get('limit_reset') or 'never'}"
            )
    if not all(ok for _, ok in tests):
        stop("don't rely on it")
    print("\nStart Claude with it:  python3 keep_key.py start")


def loosened(folder):
    """What the person's other settings open again: Claude Code adds up the lists of all settings files."""
    for p in (
        HOME / ".claude" / "settings.json",
        folder / ".claude" / "settings.json",
        folder / ".claude" / "settings.local.json",
    ):
        try:
            s = json.loads(p.read_text(encoding="utf-8")).get("sandbox", {})
        except (OSError, ValueError, AttributeError):
            continue
        if (
            s.get("excludedCommands")
            or s.get("filesystem", {}).get("allowRead")
            or s.get("filesystem", {}).get("disabled")
        ):
            yield p


def start(words):
    ready()
    mine()
    if found := list(loosened(Path.cwd())):
        stop(
            f"{found[0]} lets some commands or files out of the sandbox (excludedCommands, allowRead or disabled). Take that out first"
        )
    if Path.cwd() == HOME:
        stop(
            "go to the project's folder first: in your home folder programs could change how your computer starts"
        )
    os.execvp("claude", ["claude", "--settings", str(MINE), *words])


if __name__ == "__main__":
    does = {"set": set_, "check": check, "start": start}
    if len(sys.argv) < 2 or sys.argv[1] not in does:
        sys.exit(__doc__)
    does[sys.argv[1]](sys.argv[2:])
