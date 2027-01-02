"""The thin layer around the platform's Lean program (Organum's `Organum.Platform`, compiled with core/Main.lean). It keeps the log on disk,
fingerprints files, and asks the program before every action. It decides nothing itself."""

import datetime
import functools
import hashlib
import json
import os
import re
import shutil
import sys
from pathlib import Path

from . import plugins, records
from .project import HERE, Problem, alone, build, run

CORE = HERE / "core"
FILES = ("Main.lean", "lakefile.toml", "lean-toolchain")


def program():
    """The compiled Lean program; built on first use, once per version of its source. Others that start meanwhile wait for it."""
    version = hashlib.sha256(b"".join((CORE / f).read_bytes() for f in FILES)).hexdigest()[:12]
    home = Path.home() / ".organum" / f"platform-{version}"
    exe = (
        home
        / ".lake"
        / "build"
        / "bin"
        / ("organum-platform.exe" if os.name == "nt" else "organum-platform")
    )
    if exe.is_file() and (home / "built").is_file():
        return str(exe)
    home.mkdir(parents=True, exist_ok=True)
    with alone(home):
        if not (exe.is_file() and (home / "built").is_file()):
            if not exe.is_file():
                print("Building the platform (first use only) ...", file=sys.stderr, flush=True)
            for f in FILES:
                shutil.copy(CORE / f, home / f)
            build(home)
            (home / "built").touch()
    return str(exe)


def organum():
    """The copy of Organum the program was built from: its rules, and its script that reads declarations."""
    return Path(program()).parents[3] / ".lake" / "packages" / "organum"


@functools.lru_cache(maxsize=None)
def draft(facts):
    """What a record says about how it came in, and why it may not be entered yet, if it may not (Organum/PlatformEntry.lean). `facts` is JSON."""
    return says('"drafts": [' + facts + "]")["drafts"][0]


@functools.lru_cache(maxsize=None)
def allowed(limits, ais, origins):
    """Why an answer that these AIs helped to make and that rests on these records is refused by a challenge with these limits (Organum/PlatformTrust.lean). All are JSON."""
    return says(f'"limits": {limits}, "ais": {ais}, "origins": {origins}')["refusals"]


def shared(**question):
    """What the platform says about shared work: a publication, offers under a policy, or a library (Organum/PlatformShared.lean)."""
    return says(json.dumps(question)[1:-1])


def says(question):
    """What the platform says about something that no log is needed for."""
    out = run([program()], HERE, input='{"log": [], ' + question + "}")
    answer = json.loads(out.stdout or '{"error": "no answer"}')
    if "error" in answer:
        raise Problem(f"the platform program failed: {answer['error']} {out.stderr.strip()}")
    return answer


class Log:
    def __init__(self, p):
        self.p, self.path = p, p.root / ".organum" / "log.jsonl"
        self.steps = (
            [json.loads(l) for l in self.path.read_text(encoding="utf-8").splitlines() if l.strip()]
            if self.path.is_file()
            else []
        )

    def ask(self, action=None):
        """What the platform says about the log, with `action` done if one is given."""
        q = {"log": self.steps}
        if action:
            q["do"] = self.step(action)
        out = run([program()], self.p.root, input=json.dumps(q))
        try:
            answer = json.loads(out.stdout)
        except json.JSONDecodeError:
            raise Problem("the platform program failed: " + (out.stderr or out.stdout).strip())
        if "error" in answer:
            raise Problem(f"not allowed: {answer['error']}")
        return answer

    def told(self, found, certified=(), fallen=()):
        """What a reader is told about these statements, and about who certified these challenges: [name, words, whether it holds] each."""
        out = run(
            [program()],
            self.p.root,
            input=json.dumps(
                {"log": self.steps, "shown": found, "asked": certified, "fallen": list(fallen)}
            ),
        )
        answer = json.loads(out.stdout or '{"error": "no answer"}')
        if "error" in answer:
            raise Problem(f"the platform program failed: {answer['error']} {out.stderr.strip()}")
        if len(answer["shown"]) != len(found) or len(answer["asked"]) != len(certified):
            raise Problem("the platform program did not understand the question")
        return answer["shown"], answer["asked"]

    def step(self, action):
        now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        return {"who": self.p.submitter, "time": now, "did": action}

    def do(self, action):
        """Do it if the platform allows it, and keep it."""
        answer = self.ask(action)
        self.steps.append(self.step(action))
        self.path.parent.mkdir(exist_ok=True)
        with open(self.path, "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(self.steps[-1], ensure_ascii=False) + "\n")
        return answer

    def entered(self):
        return [s["did"]["record"]["id"] for s in self.steps if "record" in s["did"]]


def fingerprint(text):
    """A record's text without the day it was entered, hashed."""
    return hashlib.sha256(re.sub(r'entered := "[\d-]*"', "", text).encode()).hexdigest()[:32]


def files_hash(p):
    """One hash of everything a check depends on in the project."""
    fs = {
        *p.modules().values(),
        *(p.root / r["file"] for r in p.records),
        *(p.root / f for f in p.software),
        *plugins.files(p),
        *(f for r in p.records for f in records.originals(p, r)),
        *p.root.glob("claims/*.json"),
        *(
            f
            for d in ("challenges", "challenges/more", "compared", "retractions")
            for f in p.root.glob(f"{d}/*.json")
        ),
        *p.paper_files(),
        *p.root.glob("used/*"),
        *p.root.glob("Used/*.lean"),
        *(p.root / f for f in ("organum.toml", "lakefile.toml", "lakefile.lean", "lean-toolchain")),
    }
    lines = [
        f"{f.relative_to(p.root).as_posix()} {hashlib.sha256(f.read_bytes()).hexdigest()}\n"
        for f in fs
        if f.is_file()
    ]
    return hashlib.sha256("".join(sorted(lines)).encode()).hexdigest()[:16]


def describe(s):
    """One step in words."""
    ((kind, a),) = s["did"].items()
    if kind == "record":
        return f"recorded {a['id']}, from {a['origin']}"
    if kind == "retract":
        return f"retracted {a['id']}: {a['reason']}"
    if kind == "check":
        return f"checked {a['files'][:8]}: " + (
            f"passed, {len(a['claims'])} claims" if a["passed"] else "failed"
        )
    if kind == "publish":
        return f"published {a['files'][:8]}"
