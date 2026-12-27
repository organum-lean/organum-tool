"""Answers to challenges, put to use: [before] in organum.toml says when one runs, and on which data.

The challenge says what such an answer must do, so nothing about it is fixed here. What it gives is text for a person to read:
it is never taken as a yes, a proof or a reason to refuse. One that can't run is named, and the command goes on without it."""
import json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

from . import challenges as chal
from .project import HERE, Problem

MOMENTS = ("certify",)
SECONDS, MEMORY = 30, 2048      # what one may take once Lean has read the project, the memory in MB


def listed(p, moment):
    said = p.before.get(moment, [])
    said = [said] if isinstance(said, str) else said
    if not isinstance(said, list) or not all(isinstance(x, str) and x.strip() for x in said):
        raise Problem(f"organum.toml: [before] {moment} is an answer applied to data, such as \"ask reports.value\", or a list of these")
    return said


def run(p, moment, stated):
    """What each answer listed for this moment says, or why it was not run. `stated` are the certified challenges as they are now."""
    exprs = listed(p, moment)
    if not exprs: return []
    from . import share
    good = {n: {**c, "answers": []} for n, c in share.asked(p).items()} | {s["name"]: s for s in stated if s["same"]}
    blocked = [k for k, n in share.notes(p)["news"].items() if n.get("blocked")]
    here = f"Organum.{p.name}"
    # accepted answers have a namespace each, so that people can write their short names; what others published goes by its whole name
    opens = sorted({n.rsplit(".", 1)[0] for s in good.values() for n in s["answers"] if n.startswith(f"{here}.Answers.")})
    out = []
    for x in exprs:                 # one at a time, so that one that never ends costs only itself
        if no := next((k for k in blocked if k in x), None): out.append({"text": x, "why": f"Organum blocks where {no} was published"}); continue
        g = alone(p, *p.all_modules(), "--", here, *opens, "--", *good, "--", x)
        out.append({"text": x, **g, **({"certified": good[g["challenge"]]["certified"]} if "challenge" in g else {})})
    return out


def alone(p, *args):
    """Run one, with a limit on time and memory, and where this computer offers it in a space without network where nothing can be written."""
    env = chal.lean_env(p)
    lean = str(Path(env["LEAN_SYSROOT"]) / "bin" / "lean")
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        it = subprocess.Popen([*(chal.sealed(Path(d).resolve()) or []), lean, "--run", str(HERE / "Before.lean"), *args], cwd=p.root, env={**os.environ, **env, "ORGANUM_READY": str(Path(d).resolve() / "ready")},
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace")
        end, had = None, 0
        try:
            while True:
                try: out, err = it.communicate(timeout=0.2); break
                except subprocess.TimeoutExpired: pass
                if end is None:
                    if (Path(d) / "ready").exists(): end, had = time.monotonic() + SECONDS, takes(it.pid)
                    continue
                if time.monotonic() > end: return {"why": f"it was stopped after {SECONDS} seconds"}
                if takes(it.pid) - had > MEMORY: return {"why": f"it was stopped when it took more than {MEMORY} MB of memory"}
        finally:
            if it.poll() is None: it.kill(); it.communicate()
    said = next((l for l in out.splitlines() if l.startswith("{")), None)
    return json.loads(said) if said and not it.returncode else {"why": "it stopped before the end: " + (err + out).strip()[-200:]}


def takes(pid):
    """The memory, in MB, that this program and those it started hold now. Lean limits its own only while it reads a file."""
    if sys.platform == "win32":
        said = subprocess.run(["tasklist", "/FI", f"PID eq {pid}", "/FO", "CSV", "/NH"], capture_output=True, text=True, errors="replace").stdout
        return int("0" + re.sub(r"\D", "", said.strip().rsplit('","', 1)[-1])) >> 10
    rows = [tuple(map(int, l.split())) for l in subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True, text=True).stdout.splitlines()]
    ours = {pid}
    while more := {a for a, b, _ in rows if b in ours} - ours: ours |= more
    return sum(kb for a, _, kb in rows if a in ours) >> 10


def plain(s):
    """Text on one line, without anything that could move the cursor and cover what the person has to read."""
    s = "".join(c if c.isprintable() else " " for c in s)
    return s if len(s) <= 300 else s[:300] + " ..."


def lines(ran, most=20):
    for r in ran:
        if "why" in r: yield f"! {r['text']} was not run: {plain(r['why'])}"; continue
        name = r["answer"].rsplit(".", 1)[-1]
        for s in r["says"][:most]: yield f"{name}: {plain(s)}"
        if len(r["says"]) > most: yield f"{name}: and {len(r['says']) - most} more"


def used(p, stated):
    """For the check: what runs when, and what it was proved to do."""
    for m in MOMENTS:
        for r in run(p, m, stated):
            yield f"  ! {r['text']} will not run before {m}: {plain(r['why'])}" if "why" in r else \
                f"  before {m}: {r['text']}, proved to meet {chal.brief(r['challenge'])}, {r['certified']}"
