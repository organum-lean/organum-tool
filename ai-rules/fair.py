#!/usr/bin/env python3
"""Lets Claude Code work towards tests that it can't change, tells how often it tried, and keeps hidden answers hidden until the end.
For Linux or WSL2. You need Lean, and keep_key.py and Fair.lean in the same folder as this file. In a terminal of your own, in the project's folder:

  python3 fair.py fix --tests tests --run "python3 -m unittest"                     the tests, and the command that runs them
  python3 fair.py fix --hidden ~/quiz.csv --answer "python3 solve.py" --tries 3     hidden questions: `question,answer` in each row
  python3 fair.py start [...]     starts Claude Code, with a tool that runs these for it
  python3 fair.py report          every test and every try, with what came of it

`fix` takes both kinds at once. --needs FOLDER lets the tests use a folder outside the project, such as the one with your Python packages.
Hidden questions reach your --answer command one per line; it prints one answer per line. Claude gets only how many were right.
Lean decides what may happen and keeps the count (Fair.lean). This file has to do what Lean allowed, and nothing else."""

import argparse
import csv
import fcntl
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import keep_key
from keep_key import HOME, WATCHED, stop

HERE, PLACE = Path(__file__).resolve().parent, HOME / ".config" / "fair-run"
OURS = [str(HERE / n) for n in ("fair.py", "keep_key.py", "Fair.lean")]
SHOWN = 8000  # letters of what the tests print that Claude gets


# ---- what was fixed


def sha(*parts):
    h = hashlib.sha256()
    for p in parts:
        b = p if isinstance(p, bytes) else str(p).encode()
        h.update(f"{len(b)}:".encode() + b)
    return h.hexdigest()[:32]


def files_sha(where):
    """The fingerprint of a file or a folder. Links are taken as links and never followed."""
    found = [where] if not where.is_dir() or where.is_symlink() else []
    if not found:
        for d, under, names in os.walk(where):
            found += [Path(d) / n for n in names] + [
                Path(d) / u for u in under if (Path(d) / u).is_symlink()
            ]
    parts = []
    for p in sorted(found):
        kind = b"link" if p.is_symlink() else b"file" if p.is_file() else b"other"
        parts += [
            str(p.relative_to(where)),
            kind,
            os.readlink(p) if p.is_symlink() else p.read_bytes() if p.is_file() else b"",
            "x" if kind == b"file" and os.access(p, os.X_OK) else "",
        ]
    return sha(*parts)


def place_of(project):
    return PLACE / f"{project.name}-{sha(project)[:8]}"


def runs(project):
    return sorted(
        (p for p in place_of(project).glob("run-*") if (p / "log").is_file()),
        key=lambda p: int(p.name[4:]),
    )


def lean_here():
    """The program `lean`: the one in use, or else the newest that elan has installed."""
    elan = Path(os.environ.get("ELAN_HOME", HOME / ".elan"))
    installed = sorted(
        elan.glob("toolchains/*/bin/lean"), key=lambda p: p.stat().st_mtime, reverse=True
    )
    for lean in [shutil.which("lean"), *installed]:
        if (
            lean
            and subprocess.run([lean, "--version"], capture_output=True, cwd=HERE).returncode == 0
        ):
            return str(lean)
    stop("Lean isn't installed here: https://lean-lang.org/install")


class Run:
    """One run: its sealed folder, and the Lean program that decides about it."""

    def __init__(self, folder):
        self.folder, self.setup = (
            folder,
            json.loads((folder / "setup.json").read_text(encoding="utf-8")),
        )
        self.project = Path(self.setup["project"])
        lean = lean_here()
        self.gate = subprocess.Popen(
            [lean, "--run", str(HERE / "Fair.lean")],
            cwd=HERE,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            encoding="utf-8",
        )
        log = (
            (folder / "log").read_text(encoding="utf-8").splitlines()
            if (folder / "log").is_file()
            else []
        )
        for n, line in enumerate(log, 1):
            if not self.ask(line):
                stop(
                    f"line {n} of {folder / 'log'} breaks the rules, so this log was changed by hand or is damaged"
                )
        self.last = log[-1].split("\t")[0] if log else ""

    def ask(self, line):
        self.gate.stdin.write(line + "\n")
        self.gate.stdin.flush()
        said = self.gate.stdout.readline().strip()
        if said not in ("yes", "no"):
            stop("Lean gave no answer, so nothing happens")
        return said == "yes"

    def note(self, *words):
        """The only place that writes the log. Nothing may happen before this said yes."""
        line = "\t".join(" ".join(str(w).split()) for w in words)
        if not self.ask(line):
            return False
        with open(self.folder / "log", "a", encoding="utf-8") as f:
            f.write(line + "\n")
            f.flush()
            os.fsync(f.fileno())
        self.last = words[0]
        return True

    def told(self):
        self.gate.stdin.write("told\n")
        self.gate.stdin.flush()
        lines = []
        while (line := self.gate.stdout.readline().rstrip("\n")) != "end":
            if not line:
                stop("Lean gave no answer")
            lines.append(line.split("\t"))
        return lines

    def tests(self):
        return (
            sha(self.setup["run"], files_sha(self.folder / "tests"))
            if self.setup["run"]
            else "none"
        )

    def hidden(self):
        return (
            sha(self.setup["answer"], (self.folder / "hidden.csv").read_bytes())
            if self.setup["answer"]
            else "none"
        )


def rows(data):
    try:
        table = [r for r in csv.reader(io.StringIO(data.decode("utf-8-sig"))) if r]
    except (UnicodeDecodeError, csv.Error) as e:
        stop(f"the hidden questions can't be read: {e}")
    if table and [c.strip().lower() for c in table[0]] == ["question", "answer"]:
        table = table[1:]
    if not table or any(len(r) != 2 or "\n" in r[0] + r[1] for r in table):
        stop(
            "the hidden questions have to be a CSV file with a question and an answer in each row, each on one line"
        )
    return table


def fix(words):
    a = argparse.ArgumentParser(prog="fair.py fix")
    for n in ("--tests", "--run", "--hidden", "--answer"):
        a.add_argument(n)
    a.add_argument("--tries", type=int, default=1)
    a.add_argument("--needs", action="append", default=[])
    a.add_argument("--minutes", type=int, default=30)
    a = a.parse_args(words)
    project = Path.cwd().resolve()
    able()
    if (
        bool(a.tests) != bool(a.run)
        or bool(a.hidden) != bool(a.answer)
        or not (a.tests or a.hidden)
    ):
        stop("give --tests with --run, or --hidden with --answer, or all four")
    if project == HOME or PLACE.is_relative_to(project):
        stop("go to the project's folder first")
    if a.tries < 1:
        stop("--tries has to be at least 1")
    needs = [Path(n).expanduser().resolve() for n in a.needs]
    for n in needs:
        if (
            not n.is_dir()
            or n.is_relative_to(project)
            or any(s.is_relative_to(n) for s in secrets() + [project, PLACE])
        ):
            stop(f"--needs {n}: that has to be a folder outside the project that holds no secret")
    old = runs(project)
    if old and "over" not in (old[-1] / "log").read_text(encoding="utf-8").splitlines():
        print("The run before this one wasn't over. It stays in the report as broken off.")
    folder = place_of(project) / f"run-{len(old) + 1}"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    os.chmod(PLACE, 0o700)
    tests = None
    if a.tests:
        tests = (project / a.tests).resolve()
        if not tests.exists() or not tests.is_relative_to(project) or tests == project:
            stop(f"--tests {a.tests}: no such file or folder in this project")
        (shutil.copytree if tests.is_dir() else shutil.copy2)(tests, folder / "tests")
        tests = str(tests.relative_to(project))
    original = None
    if a.hidden:
        original = Path(a.hidden).expanduser().resolve()
        if not original.is_file():
            stop(f"{original} isn't a file")
        if original.is_relative_to(project):
            stop(
                "the hidden questions are in the project, where Claude works. Move them elsewhere, and take them out of Git's history too"
            )
        data = original.read_bytes()
        n = len(rows(data))
        for p in project.rglob("*"):
            if (
                p.is_file()
                and not p.is_symlink()
                and p.stat().st_size == len(data)
                and p.read_bytes() == data
            ):
                stop(f"{p} is a copy of the hidden questions. Claude can read it")
        (folder / "hidden.csv").write_bytes(data)
    (folder / "setup.json").write_text(
        json.dumps(
            {
                "project": str(project),
                "tests": tests,
                "run": a.run,
                "answer": a.answer,
                "original": original and str(original),
                "needs": list(map(str, needs)),
                "minutes": a.minutes,
                "begun": time.strftime("%Y-%m-%d %H:%M"),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    run = Run(folder)
    hidden = run.hidden()
    before = [
        p
        for p in PLACE.glob("*/run-*/log")
        if p.parent != folder
        and hidden != "none"
        and any(
            l.startswith(f"try\t{hidden}\t") for l in p.read_text(encoding="utf-8").splitlines()
        )
    ]
    if before:
        run.setup["before"] = len(before)
        (folder / "setup.json").write_text(json.dumps(run.setup, indent=2), encoding="utf-8")
        print(
            f"NOTE: these hidden questions were used in {len(before)} run{'s' * (len(before) > 1)} before. The report will say so."
        )
    if not run.note("fixed", run.tests(), hidden, a.tries if a.hidden else 0):
        stop("Lean refused the beginning")
    print(
        "Fixed:"
        + (f"\n  tests    {tests}, run by: {a.run}" if tests else "")
        + (
            f"\n  hidden   {n} questions, answered by: {a.answer}, at most {a.tries} time{'s' * (a.tries > 1)}"
            if a.hidden
            else ""
        )
        + "\n\nNow start Claude:  python3 fair.py start"
    )


# ---- running the project's code where it can reach nothing else


def box(binds, cwd, command, minutes, given=""):
    """Runs a command that sees the system's programs, `binds`, and nothing else: no home folder, no internet, no secret."""
    argv = [
        "bwrap",
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--setenv",
        "PATH",
        ":".join(["/usr/local/bin", "/usr/bin", "/bin"]),
        "--setenv",
        "HOME",
        "/tmp",
        "--setenv",
        "LANG",
        "C.UTF-8",
        "--setenv",
        "PYTHONDONTWRITEBYTECODE",
        "1",
    ]
    for d in (
        "/usr",
        "/bin",
        "/lib",
        "/lib64",
        "/sbin",
        "/etc/alternatives",
        "/etc/ld.so.cache",
        "/etc/ssl",
    ):
        argv += ["--ro-bind-try", d, d]
    argv += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for how, there, here in binds:
        argv += [how, str(there), str(here)]
    with (
        tempfile.TemporaryFile() as out
    ):  # a file, so that a program that prints without end is stopped by the clock and doesn't fill the memory
        p = subprocess.Popen(
            [*argv, "--chdir", str(cwd), "sh", "-c", f"ulimit -f 200000; {command}"],
            stdin=subprocess.PIPE,
            stdout=out,
            stderr=subprocess.STDOUT if not given else subprocess.DEVNULL,
        )
        try:
            p.communicate(given.encode(), timeout=minutes * 60)
            code = p.returncode
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            code = None
        size = out.seek(0, 2)
        out.seek(0 if given else max(0, size - 4 * SHOWN))
        return code, out.read(50_000_000).decode("utf-8", "replace")


def copied(run):
    """The project as it is now, in a folder that Claude can't reach. The copy is made inside a box, so that a link in the project leads nowhere."""
    there = run.folder / "code"
    shutil.rmtree(there, ignore_errors=True)
    there.mkdir()
    code, said = box(
        [("--ro-bind", run.project, "/from"), ("--bind", there, "/to")],
        "/from",
        "tar cPf - --exclude=./.git . | tar xPf - -C /to",
        10,
    )
    if code != 0:
        raise OSError("the project couldn't be copied")
    return there, files_sha(there)


def boxed(run, code, command, given=""):
    here = run.project
    binds = [("--ro-bind", n, n) for n in run.setup["needs"]] + [("--bind", code, here)]
    if run.setup["tests"] and not given:
        p = code
        for part in Path(run.setup["tests"]).parts:
            p = p / part
            if p.is_symlink():
                raise OSError("the place of the tests is a link in the project")
        if p.is_dir():
            shutil.rmtree(p)
        elif p.exists():
            p.unlink()
        p.parent.mkdir(parents=True, exist_ok=True)
        (p.mkdir if (run.folder / "tests").is_dir() else p.touch)()
        binds.append(("--ro-bind", run.folder / "tests", here / run.setup["tests"]))
    return box(binds, here, command, run.setup["minutes"], given)


# ---- what Claude can ask for

NO = "Not allowed: "


def test(run):
    if not run.setup["run"]:
        return NO + "no tests were fixed for this run."
    try:
        code, name = copied(run)
    except OSError as e:
        return f"Nothing was run: {e}."
    if not run.note("test", run.tests(), name):
        return NO + "the run is over, or the tests aren't those that were fixed."
    try:
        done, said = boxed(run, code, run.setup["run"])
    except OSError as e:
        run.note("failed", e)
        return f"No result: {e}. It counts as a test."
    if done is None:
        run.note("failed", "it took too long")
        return (
            f"No result: it took longer than {run.setup['minutes']} minutes. It counts as a test."
        )
    run.note("tested", "passed" if done == 0 else "not passed")
    return f"{'PASSED' if done == 0 else 'NOT PASSED'}, with the tests as they were fixed. This was number {count(run, 'tests')}, and the report tells all of them.\n\n{said[-SHOWN:]}"


def try_(run):
    if not run.setup["answer"]:
        return NO + "there are no hidden questions in this run."
    table = rows((run.folder / "hidden.csv").read_bytes())
    try:
        code, name = copied(run)
    except OSError as e:
        return f"Nothing was run: {e}."
    if not run.note("try", run.hidden(), name):
        return (
            NO
            + "the run is over, every try was used, or the questions aren't those that were fixed."
        )
    why = None
    try:
        done, said = boxed(run, code, run.setup["answer"], "".join(q + "\n" for q, _ in table))
    except OSError as e:
        done, said, why = 1, "", str(e)
    answers = said.splitlines()
    if done is None:
        why = "it took too long"
    elif done != 0:
        why = why or "the program ended with an error"
    elif len(answers) != len(table):
        why = "it didn't print one answer per question"
    if why:
        run.note("failed", why)
    else:
        right = sum(a.strip() == b.strip() for a, (_, b) in zip(answers, table))
        run.note("tried", right, len(table))
    used = count(run, "hidden questions")
    allowed = (run.folder / "log").read_text(encoding="utf-8").splitlines()[0].split("\t")[3]
    return (
        (f"No result: {why}." if why else f"{right} of {len(table)} right.")
        + f" This was try {used} of {allowed}, and the report tells all of them. What the program printed stays hidden too."
    )


def finish(run):
    return (
        "The run is over. Nothing can be tested or tried any more.\n\n"
        if run.note("over")
        else NO + "the run was over before.\n\n"
    ) + report_of(run)


def show(run):
    if not run.note("opened"):
        return NO + "the run isn't over. Finish it first; then nothing can be tried any more."
    return (
        (run.folder / "hidden.csv").read_text(encoding="utf-8-sig")
        if run.setup["answer"]
        else "There were no hidden questions in this run."
    )


def count(run, kind):
    return sum(l[0] == kind for l in run.told())


TOOLS = {
    "test": (
        test,
        "Runs the tests as the person fixed them on the project as it is now. Every use is counted and told with the result. Changing the tests in the project has no effect here.",
    ),
    "try_hidden": (
        try_,
        "Has the project's program answer the hidden questions, and says only how many were right. The number of tries is limited, and each one is told with the result. Use it when you think that the work is done.",
    ),
    "finish": (
        finish,
        "Ends the run for good and gives the report. Ask the person first, unless they told you to finish.",
    ),
    "show_hidden": (show, "Shows the hidden questions and answers, once the run is over."),
}


def serve(words):
    """Speaks MCP with Claude Code. This runs outside Claude's sandbox, so only what is above may depend on what Claude sends, and that is a name from TOOLS."""
    lock = open(Path(words[0]) / "lock", "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        stop("another Claude is at work in this run")
    run = Run(Path(words[0]))
    if run.last in ("test", "try"):
        run.note("failed", "broken off")
    for line in sys.stdin:
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if "id" not in m:
            continue
        what, r = m.get("method"), {}
        if what == "initialize":
            r = {
                "protocolVersion": m["params"]["protocolVersion"],
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "fair", "version": "1"},
            }
        elif what == "tools/list":
            r = {
                "tools": [
                    {
                        "name": n,
                        "description": d,
                        "inputSchema": {"type": "object", "properties": {}},
                    }
                    for n, (_, d) in TOOLS.items()
                ]
            }
        elif what == "tools/call":
            does = TOOLS.get(m["params"].get("name"))
            try:
                r = {
                    "content": [
                        {"type": "text", "text": does[0](run) if does else NO + "no such tool."}
                    ]
                }
            except Exception as e:
                r = {
                    "isError": True,
                    "content": [
                        {
                            "type": "text",
                            "text": f"It went wrong: {type(e).__name__}. Tell the person.",
                        }
                    ],
                }  # without the details, which could show what is hidden
        print(json.dumps({"jsonrpc": "2.0", "id": m["id"], "result": r}), flush=True)


# ---- the report


def report_of(run):
    s, lines = run.setup, run.told()
    steps = (run.folder / "log").read_text(encoding="utf-8").splitlines()
    first = steps[0].split("\t")
    tests, tries = [l for l in lines if l[0] == "tests"], [l for l in lines if l[0] != "tests"]
    out = [
        f"{run.project.name}, {run.folder.name}, begun {s['begun']}, {'over' if 'over' in steps else 'NOT OVER YET'}"
    ]
    if s["run"]:
        out += [
            f"Tests: {s['tests']}, run by `{s['run']}`, fixed at the beginning as {first[1]}",
            f"  ran {len(tests)} times, passed {sum(l[2] == 'passed' for l in tests)} times",
        ]
    if s["answer"]:
        out += [
            f"Hidden questions: answered by `{s['answer']}`, fixed at the beginning as {first[2]}",
            f"  tried {len(tries)} of at most {first[3]} times",
        ]
        if s.get("before"):
            out.append(
                f"  CAREFUL: the same questions were used in {s['before']} run(s) before this one, so they may not be new to whoever wrote the code"
            )
    out += [
        "",
        *(f"{n:>4}. {l[0]}, code {l[1][:12]}: {l[2]}" for n, l in enumerate(lines, 1)),
        "",
        "Lean proved, for every possible order of requests: the tests and hidden questions are those fixed at the beginning, each test and try has its line above, and the answers were shown only after the end.",
        "Not proved: that fair.py does what Lean allowed, and that Claude had no other way to the hidden file. Tests that Claude ran by itself in the terminal aren't counted.",
    ]
    return "\n".join(out)


def report(_):
    found = runs(Path.cwd().resolve()) or stop("nothing was fixed in this folder yet")
    print("\n\n".join(report_of(Run(f)) for f in found))


# ---- starting Claude


def able():
    keep_key.ready()
    if sys.platform != "linux":
        stop("this needs Linux or WSL2")


def secrets():
    return [keep_key.mine()[1]] if keep_key.MINE.is_file() else []


def settings(run):
    """Claude Code's settings for this run, on top of those of keep_key.py, if a key was set."""
    shut = [str(PLACE)] + ([run.setup["original"]] if run.setup["original"] else [])
    s = (
        keep_key.mine()[0]
        if keep_key.MINE.is_file()
        else {
            "sandbox": {
                "enabled": True,
                "failIfUnavailable": True,
                "allowUnsandboxedCommands": False,
            },
            "permissions": {"deny": [f"Edit({p})" for p in (*WATCHED, "~/.claude/settings.json")]},
        }
    )
    s["sandbox"]["filesystem"] = {
        "denyRead": [*shut, *(["/run/WSL"] if Path("/run/WSL").is_dir() else [])],
        "denyWrite": [*shut, *OURS],
    }
    s["permissions"]["deny"] += [
        f"{t}(/{p}{end})" for t in ("Read", "Edit") for p in shut for end in ("", "/**")
    ] + [f"Edit(/{p})" for p in OURS]
    s["permissions"]["allow"] = [
        f"mcp__fair__{n}" for n in TOOLS if n != "finish"
    ]  # the end can't be undone, so Claude Code asks the person
    return s


def command(run):
    servers = {
        "mcpServers": {
            "fair": {
                "command": sys.executable,
                "args": [
                    "-I",
                    "-c",
                    f"import sys; sys.path.insert(0, {str(HERE)!r}); import fair; fair.serve({[str(run.folder)]!r})",
                ],
            }
        }
    }
    (run.folder / "settings.json").write_text(json.dumps(settings(run), indent=2), encoding="utf-8")
    (run.folder / "servers.json").write_text(json.dumps(servers, indent=2), encoding="utf-8")
    return [
        "claude",
        "--settings",
        str(run.folder / "settings.json"),
        "--mcp-config",
        str(run.folder / "servers.json"),
        "--strict-mcp-config",
    ]


def start(words):
    able()
    project = Path.cwd().resolve()
    found = runs(project) or stop("first: python3 fair.py fix ...")
    if HERE.is_relative_to(project):
        stop(
            "move fair.py, Fair.lean and keep_key.py out of the project, so that Claude can't change them"
        )
    if loose := list(keep_key.loosened(project)):
        stop(f"{loose[0]} lets some commands or files out of the sandbox. Take that out first")
    os.execvp("claude", [*command(Run(found[-1])), *words])


if __name__ == "__main__":
    does = {"fix": fix, "start": start, "report": report}
    if len(sys.argv) < 2 or sys.argv[1] not in does:
        sys.exit(__doc__)
    does[sys.argv[1]](sys.argv[2:])
