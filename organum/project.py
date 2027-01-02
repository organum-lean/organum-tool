"""The local project: its settings (organum.toml), its Lean files, and what Lean says they declare."""

import atexit
import contextlib
import functools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent


# The words that had another name before Dec 27, 2026, and what to type now
OLD = {
    "enter": "`organum record NAME` looks at what waits",
    "compare": "`organum record NAME --compared`",
    "retract": '`organum withdraw NAME --wrong "why"`',
    "remove": "`organum withdraw NAME` for a record of yours, `organum use --stop OWNER/PROJECT` for somebody else's work",
    "claims": "`organum show claims`",
    "page": "`organum show page`",
    "log": "`organum show log`",
    "who": "`organum show me`, and `organum set name` or `organum set key FILE` to use yours on another computer",
    "ai": "`organum set ai NAME`, and `organum show me` lists yours",
    "push": "`organum publish` publishes in a repository of your own. Organum's shared library isn't open yet",
}
OWN = {
    "new",
    "open",
    "record",
    "ask",
    "certify",
    "answer",
    "find",
    "show",
    "check",
    "publish",
    "use",
    "withdraw",
    "set",
    "freeze",
    *OLD,
}  # commands no plugin can replace


class Problem(Exception):
    """Something the person has to fix; printed without a traceback."""


def nearest(folder):
    """The project's folder: this one, one above it, or the only one directly inside it. None if there is none."""
    here = Path(folder).resolve()
    for d in [here, *here.parents]:
        if (d / "organum.toml").is_file():
            return d
    inside = [f.parent for f in here.glob("*/organum.toml")]
    return inside[0] if len(inside) == 1 else None


class Project:
    def __init__(self, root=None):
        here = Path(root or ".").resolve()
        self.root = next(
            (
                d
                for d in ([here] if root else [here, *here.parents])
                if (d / "organum.toml").is_file()
            ),
            here,
        )
        settings = self.root / "organum.toml"
        if not settings.is_file():
            raise Problem(
                "no organum.toml here. Start a project with `organum new NAME`, or go to its folder."
            )
        try:
            t = tomllib.loads(settings.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as e:
            raise Problem(f"organum.toml: {e}")
        self.name = t.get("name", "")
        if not re.fullmatch(r"[A-Z]\w*", self.name):
            raise Problem('organum.toml: `name` must be a capitalised word, such as "Ponds"')
        if self.name == "Used":
            raise Problem(
                "organum.toml: `Used` is the folder for other people's work. Give the project another name"
            )
        self.submitter = t.get(
            "submitter", ""
        )  # the tag every record carries, the fingerprint of their first key, see keys.py
        self.who = t.get("called") or self.submitter  # the name people read; it proves nothing
        self.known = (
            {**t.get("people", {}), self.submitter: self.who}
            if self.who != self.submitter
            else dict(t.get("people", {}))
        )  # names for tags, for reading
        try:
            self.known = {
                n: x["called"]
                for n, x in json.loads(
                    (self.root / "used" / "packages.json").read_text(encoding="utf-8")
                )["people"].items()
            } | self.known
        except (OSError, ValueError, KeyError):
            pass
        self.opened = t.get(
            "opened", ""
        )  # the tag of whoever wrote it first, in a copy that `organum open` made
        self.lean = t.get("lean", [self.name])  # the project's Lean libraries
        self.software = t.get("software", [])  # Python files that use `follows`
        self.records = t.get("records", [])
        self.readers = {
            k.lower().lstrip("."): v for k, v in t.get("read", {}).items()
        }  # plugins, see plugins.py
        self.commands = t.get("commands", {})
        taken = OWN & set(self.commands)
        if taken:
            raise Problem(
                f"organum.toml: `{min(taken)}` is the tool's own command; give yours another name"
            )
        self.links = t.get("follows", [])
        self.claims = t.get("claims", [])  # what the paper claims, see claims.py
        self.paper = t.get("paper", {})  # its text and sentences, see sentences.py
        self.before = t.get("before", {})  # answers put to use, see before.py
        if not isinstance(self.before, dict) or set(self.before) - {"certify"}:
            raise Problem("organum.toml: the only moment under [before] is `certify`")
        self.explain = t.get(
            "explain", {}
        )  # who explains a challenge before it is certified, see explain.py
        if not isinstance(self.explain, dict) or set(self.explain) - {"run"}:
            raise Problem(
                "organum.toml: [explain] takes `run`, a program that reads the question and prints the explanation"
            )
        self.needs = t.get("needs", {})  # programs that get data an AI asks for, see drafting.py
        if not isinstance(self.needs, dict) or any(
            not re.fullmatch(r"[a-z]\w*", n, re.ASCII)
            or not isinstance(x, dict)
            or set(x) - {"run", "about", "asks", "with"}
            or not {"run", "about", "asks"} <= set(x)
            or not all(isinstance(v, str) and v.strip() for v in x.values())
            for n, x in self.needs.items()
        ):
            raise Problem(
                'organum.toml: each program under [needs] has a name and says what it runs, what one row is and what it must be told: papers = { run = "python tools/papers.py", about = "one paper", asks = "a topic, in a few words" }'
            )
        self.mathlib = t.get("mathlib", False)  # see base.py
        if not isinstance(self.mathlib, bool):
            raise Problem("organum.toml: `mathlib` is true or false")
        self.last_check = self.root / ".organum" / "check.json"

    def modules(self):
        """Every Lean module of the project, by name."""
        out = {}
        for lib in self.lean:
            if (self.root / f"{lib}.lean").is_file():
                out[lib] = self.root / f"{lib}.lean"
            for f in sorted((self.root / lib).rglob("*.lean")):
                out[".".join(f.relative_to(self.root).with_suffix("").parts)] = f
        return out

    def all_modules(self):
        """The project's modules, and those that `organum use` took in."""
        return [
            *self.modules(),
            *(f"Used.{f.stem}" for f in sorted((self.root / "used").glob("*.zip"))),
        ]

    def paper_files(self):
        """The paper's text and the list of its sentences."""
        text, listed = self.paper.get("text", []), self.paper.get("sentences")
        fs = {
            f
            for g in ([text] if isinstance(text, str) else text)
            for f in self.root.glob(g)
            if f.is_file()
        }
        return sorted(fs | ({self.root / listed} if listed else set()))

    def lean_json(self, script, *args):
        """Run a Lean script on the built project; the JSON lines it prints."""
        out = run(["lake", "env", "lean", "--run", str(script), *args], self.root)
        if out.returncode:
            if m := re.search(r"unknown module prefix '(\w+)'", out.stderr):
                raise Problem(
                    f'`lake build` leaves out {m[1]}: add "{m[1]}" to defaultTargets in lakefile.toml'
                )
            raise Problem("could not read the built files:\n" + (out.stderr + out.stdout).strip())
        return [json.loads(l) for l in out.stdout.splitlines() if l.startswith("{")]

    def index(self, entries):
        """One dict per declaration, as Organum's own script `entries` reads them. Build first."""
        index = [e for e in self.lean_json(entries, *self.modules()) if "name" in e]
        out = [
            e["name"] for e in index if not e["name"].startswith("Organum.")
        ]  # the script follows only these
        if out:
            raise Problem(
                f"put every declaration in the namespace Organum.{self.name}, or another one under Organum. Outside it:\n  "
                + "\n  ".join(out[:10])
            )
        return index

    def label(self, declaration):
        """A name as people see it outside the project: person/project/name."""
        return f"{self.who.lower()}/{self.name.lower()}/{declaration.removeprefix('Organum.').removeprefix(self.name + '.')}"


def short(name):
    """The last part of a declaration's name, and whose it is if it was published by somebody else."""
    m = re.match(r"Organum\.(\w+)_([0-9a-f]{32})\.", name)
    return name.rsplit(".", 1)[-1] + (f" ({m[1]}, by {m[2]})" if m else "")


def find_lean():
    """Lean's installer puts it here; a terminal opened before that does not know."""
    if not shutil.which("lake"):
        os.environ["PATH"] += os.pathsep + str(
            Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "bin"
        )


def run(cmd, cwd, **kw):
    cmd = [shutil.which(cmd[0]) or cmd[0], *cmd[1:]] if cmd[0] in ("lake", "lean") else cmd
    try:
        return allowed_to_start(
            subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf-8", **kw),
            cmd[0],
        )
    except FileNotFoundError:
        raise Problem(
            f"`{cmd[0]}` not found. "
            + ("Install Lean: https://lean-lang.org/install/" if cmd[0] in ("lake", "lean") else "")
        )
    except OSError as e:
        if getattr(e, "winerror", None) == 4551:
            raise Blocked(blocked(cmd[0]))
        raise


class Stopped(Problem):
    """It took more than it may."""


class Blocked(Problem):
    """The computer's own protection kept a program from starting."""


# How Windows says so: a program that may not load one of its files ends with 0xC0E90002, and one that may not start at all gives error 4551
REFUSED = re.compile(r"(?i)0xc0e90002|(?<!\d)3236495362(?!\d)|-1058471934(?!\d)|os error 4551")


def allowed_to_start(out, name):
    """What a program gave, unless Windows kept it, or one that it started, from starting."""
    if (
        out.returncode & 0xFFFFFFFF == 0xC0E90002
        or out.returncode
        and REFUSED.search((out.stdout or "") + (out.stderr or ""))
    ):
        raise Blocked(blocked(name))
    return out


def smart_app_control():
    """Whether Windows' Smart App Control is on."""
    if sys.platform != "win32":
        return False
    import winreg

    try:
        with winreg.OpenKey(
            winreg.HKEY_LOCAL_MACHINE, r"SYSTEM\CurrentControlSet\Control\CI\Policy"
        ) as k:
            return winreg.QueryValueEx(k, "VerifiedAndReputablePolicyState")[0] == 1
    except OSError:
        return False


def blocked(name):
    what = (
        "Lean"
        if Path(name).stem in ("lake", "lean", "leanchecker", "leanchecker-paranoid", "leanexport")
        else Path(name).name
    )
    who = (
        "Smart App Control, a protection of Windows, is on and doesn't know all the files of this program"
        if smart_app_control()
        else "A protection of Windows, such as Smart App Control or a rule of your organization, doesn't allow all the files of this program"
    )
    return f"Windows doesn't let {what} start on this computer, so nothing was checked. {who}. Your project isn't the cause. Leave the protection on: Organum needs another computer for now"


def starts(cwd):
    """Refuse to blame a project if Lean itself doesn't run here."""
    out = run(["lean", "--version"], cwd)
    if out.returncode:
        raise Problem(
            f"Lean can't start on this computer, so nothing was checked (it ended with code {out.returncode}). Your project isn't the cause.\n"
            + (out.stderr + out.stdout).strip()[-600:]
        )


def watched(cmd, cwd, env, seconds, memory, into=None):
    """Run it, and stop it when it takes longer than so many seconds or more than so many MB of memory. What it prints goes to the
    open file `into`, if there is one."""
    it = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdout=into or subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    end, wait = time.monotonic() + seconds, 0.2
    try:
        while True:
            try:
                out, err = it.communicate(timeout=wait)
                return allowed_to_start(
                    subprocess.CompletedProcess(cmd, it.returncode, out, err), cmd[0]
                )
            except subprocess.TimeoutExpired:
                wait = min(2, wait * 1.5)
            if time.monotonic() > end:
                raise Stopped(f"it was stopped after {seconds // 60} minutes")
            if takes(it.pid) > memory:
                raise Stopped(f"it was stopped when it took more than {memory >> 10} GB of memory")
    finally:
        if it.poll() is None:
            it.kill()
            it.communicate()


def takes(pid):
    """The memory, in MB, that this program and those it started hold now. Lean limits its own only while it reads a file."""
    if sys.platform == "win32":
        said = subprocess.run(
            ["tasklist", "/FI", f"PID eq {pid}", "/FO", "CSV", "/NH"],
            capture_output=True,
            text=True,
            errors="replace",
        ).stdout
        return int("0" + re.sub(r"\D", "", said.strip().rsplit('","', 1)[-1])) >> 10
    rows = [
        tuple(map(int, l.split()))
        for l in subprocess.run(
            ["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True, text=True
        ).stdout.splitlines()
    ]
    ours = {pid}
    while more := {a for a, b, _ in rows if b in ours} - ours:
        ours |= more
    return sum(kb for a, _, kb in rows if a in ours) >> 10


@functools.lru_cache(maxsize=None)
def script(name):
    """One of the Lean scripts beside this file that follow Behind.lean, with that in front, as one file for as long as this command runs."""
    d = Path(tempfile.mkdtemp())
    atexit.register(shutil.rmtree, d, ignore_errors=True)
    write(
        d / f"{name}.lean",
        "\n".join((HERE / f"{n}.lean").read_text(encoding="utf-8") for n in ("Behind", name)),
    )
    return d / f"{name}.lean"


def build(cwd, explain=None, instead=None):
    """`lake build`, showing only what went wrong; `explain` may say it in words. What `instead` says, if it says anything,
    takes the place of all that."""
    out = run(["lake", "build"], cwd)
    if out.returncode:
        starts(cwd)
        text = (out.stdout + out.stderr).splitlines()
        if instead and (told := instead("\n".join(text))):
            raise Problem(told)
        said, all_of_it = explain(cwd, "\n".join(text)) if explain else ([], False)
        if said:
            said = ["Lean does not accept these claims:", *said]
        if all_of_it:
            raise Problem("\n".join(said))
        first = next((i for i, l in enumerate(text) if re.search(r"^(✖|error)", l)), 0)
        raise Problem(
            "\n".join([*said, "Lean does not accept the project:"])
            + "\n"
            + "\n".join(text[first : first + 40])
        )


@contextlib.contextmanager
def alone(root):
    """One command at a time in this project or folder: the others wait. Whatever this one starts belongs to it. The system frees it if a program dies."""
    f = Path(root).resolve() / ".organum" / "busy"
    if os.environ.get("ORGANUM_BUSY") == str(f):
        yield
        return
    f.parent.mkdir(exist_ok=True)
    with f.open("a+b") as h:
        if os.name == "nt":
            import msvcrt

            def take():
                h.seek(0)
                msvcrt.locking(h.fileno(), msvcrt.LK_NBLCK, 1)

            def leave():
                h.seek(0)
                msvcrt.locking(h.fileno(), msvcrt.LK_UNLCK, 1)
        else:
            import fcntl

            def take():
                fcntl.flock(h, fcntl.LOCK_EX | fcntl.LOCK_NB)

            def leave():
                fcntl.flock(h, fcntl.LOCK_UN)

        said = False
        while True:
            try:
                take()
                break
            except OSError:
                if not said and sys.stderr.isatty():
                    print("another command is at work here, so this one waits", file=sys.stderr)
                said = True
                time.sleep(0.1)
        outer = os.environ.get("ORGANUM_BUSY")
        os.environ["ORGANUM_BUSY"] = str(f)
        try:
            yield
        finally:
            if outer:
                os.environ["ORGANUM_BUSY"] = outer
            else:
                del os.environ["ORGANUM_BUSY"]
            leave()


def write(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
