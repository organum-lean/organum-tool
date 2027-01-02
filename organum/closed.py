"""A closed project: the only doors an AI has, for work where a reader must know what it looked at. Each use is written down in trace/, and
each entry carries the fingerprint of the one before. Rows of a table stay hidden until a person has certified the challenge.
Before each step a gate written in Lean is asked (Gate.lean, gate.py): a step that breaks one of the nine rules of Workflow.lean doesn't happen.

  organum-mcp --closed FOLDER         serves the doors (MCP over stdin and stdout); the plugin organum-closed starts it
  organum-mcp --closed FOLDER close   makes the trace a table for `organum record`
  organum-mcp --closed FOLDER shut PROGRAM INPUT ...   runs a program that the AI wrote where only these files exist (shut.py)
  organum-mcp --closed FOLDER log N   prints its first N steps as the table that `finish` enters and Lean checks (Workflow.lean)

What this can't keep out: what a model remembers, and a person who switches the plugin off. Then Claude Code's own log says so."""

import csv
import datetime
import hashlib
import io
import json
import os
import queue
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
import urllib.parse
import urllib.request
from collections import Counter
from importlib.metadata import version
from pathlib import Path

from . import gate as guard
from . import shut, team

P = NAME = T = KEEP = None  # the project, set by `at`
TOOLS = os.environ.get(
    "ORGANUM_DOOR", "mcp__plugin_organum-closed_door__"
)  # what Claude Code calls the doors, in full, so that nobody else's tool can pass for one
VIEW = "mcp__plugin_organum_view__show_answer"  # shows a finished answer to the person


def at(folder):
    global P, NAME, T, KEEP
    guard.forget()
    P = Path(folder).resolve()
    try:
        NAME = tomllib.loads((P / "organum.toml").read_text(encoding="utf-8"))[
            "name"
        ]  # the folder can have another name, such as that of a repository
    except (OSError, KeyError, ValueError):
        NAME = P.name
    T, KEEP = P / "trace" / "trace.jsonl", P / "data" / "originals"


PYTHON = "python" if os.name == "nt" else "python3"
sha = lambda b: hashlib.sha256(b).hexdigest()
TABLES = (
    ".csv",
    ".tsv",
    ".json",
    ".jsonl",
    ".xlsx",
    ".xls",
    ".zip",
    ".gz",
    ".rds",
    ".sav",
    ".parquet",
)


def face(f):
    """What changes whenever a file does. Windows keeps no time of the last change that can't be set back, so there it is the content itself."""
    s = f.stat()
    return (
        str(f),
        s.st_ino,
        s.st_size,
        s.st_mtime_ns,
        sha(f.read_bytes()) if os.name == "nt" else s.st_ctime_ns,
    )


HELD = {}  # what was worked out from files, with their faces then. A log of a thousand steps is asked for thousands of times in one answer


def held(what, faces, make):
    """What was worked out last time, if none of these files changed since."""
    if what not in HELD or HELD[what][0] != faces:
        HELD[what] = faces, make()
    return HELD[what][1]


def steps():
    """The log as it stands in its file. Nobody changes what this gives. If something else happened to the file than new lines at its end, the gate has to read it anew too."""
    try:
        now = face(T)
    except FileNotFoundError:
        return []
    was = HELD.get("log")
    s = held(
        "log", now, lambda: [json.loads(l) for l in T.read_text(encoding="utf-8").splitlines()]
    )
    if was and was[1] is not s and was[0][0] == now[0] and s[: len(was[1])] != was[1]:
        guard.forget()
    return s


def plain(stem):
    """A challenge's name as the AIs use it: without the namespace inside the project in which it stands, such as `Range` for `Smith2020.Range`, unless two would be called the same."""
    short = stem.rsplit(".", 1)[-1]
    return (
        short
        if sum(f.stem.rsplit(".", 1)[-1] == short for f in (P / "challenges").glob("*.json")) < 2
        else stem
    )


def kept_as(name):
    """The file that holds a certification, found by either name."""
    f = P / "challenges" / f"{name}.json"
    return (
        f
        if f.exists()
        else next(
            (x for x in (P / "challenges").glob(f"*.{name}.json") if plain(x.stem) == name), f
        )
    )


def saved(name):
    """The text of a certification."""
    f = kept_as(name)
    return held(f"challenge {f.stem}", face(f), lambda: f.read_text(encoding="utf-8"))


WHO = LEAD = os.environ.get(
    "DOOR_WHO", "AI"
)  # who sits at this door: set by whoever starts it, never by a request

CALL = None  # the request that is being answered, until an entry carries it


def call_of(door, a):
    """A request in one line, the same whether it is read from here or from Claude Code's own log."""
    return f"{door}: " + str(
        next(
            (
                a[k]
                for k in ("address", "words", "file", "module", "challenge")
                if a.get(k) and (k != "file" or door == "read")
            ),
            a.get("name", ""),
        )
    )


QUIET = (
    "certified",
    "opens",
    "values",
    "tested",
    "used",
    "real run",
    "finished",
    "crashed",
    "gave",
    "listed",
    "left",
    "fetched",
)  # what the software adds to a step of the AI


def entry(s, door, asked, got, who, about, call=None):
    """The next entry of the log, with its mark."""
    e = {
        "n": len(s) + 1,
        "who": who or WHO,
        "door": door,
        "asked": asked,
        **({"about": about} if about else {}),
        "got": sha(got),
        "at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "before": s[-1]["mark"] if s else "start",
    }
    if call:
        e["call"] = call
    e["mark"] = sha(json.dumps(e, sort_keys=True).encode())
    return e


def note(door, asked, got, who=None, about=""):
    """One more entry, written before anything is done or the AI sees anything. If a rule forbids the step, this stops it."""
    global CALL
    with guard.alone(P):
        s = steps()
        call = CALL if door not in QUIET and who != "software" else None
        e = entry(s, door, asked, got, who, about, call)
        if no := guard.current(P, s, unfit, team.on()).ask("add", e):
            raise guard.Refused(f"refused by the gate: {guard.WHY[no]}")
        T.parent.mkdir(exist_ok=True)
        with T.open("a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(e, sort_keys=True) + "\n")
            f.flush()
            os.fsync(f.fileno())
        guard.GATE.n, guard.GATE.last = e["n"], e["mark"]
    if call:
        CALL = None
    return e


def unfit():
    """Why this log can't be gone on with, or None."""
    if n := broken():
        return f"the log is broken at step {n}"
    if any(
        e["door"] == "certified"
        and e.get("about") != "rules"
        and kept_as(e["asked"]).exists()
        and about_work(e["asked"])
        for e in steps()
    ):
        return "the log was begun by an older version of organum, which had no gate"


def forbidden(door, asked, who=None, about=""):
    """The rule that would forbid this step now, or None. Nothing is written down."""
    s = steps()
    return guard.current(P, s, unfit, team.on()).ask("ask", entry(s, door, asked, b"", who, about))


ALL = "every question"  # what a person leaves by certifying the rules of a team (Team.lean)


def left_to_ai():
    """The questions that a person left to the AI, as a test for a name."""
    l = {s["asked"] for s in steps() if s["door"] == "left"}
    return lambda name: name in l or ALL in l


def certified():
    """The challenges that count as certified: by a person, or by the AI where a person left that one to it. The first time each is seen, that is written down too."""

    def now():
        return [
            face(f)
            for f in [T, P / "organum.toml", *sorted((P / "challenges").glob("*.json"))]
            if f.exists()
        ] + [team.on()]

    before = now()
    if "certified" in HELD and HELD["certified"][0] == before:
        return [*HELD["certified"][1]]
    out = sort_out()
    if now() == before:
        HELD["certified"] = (
            before,
            [*out],
        )  # otherwise something was written down just now, and the next one looks again
    return out


def sort_out():
    out, left = [], left_to_ai()
    for f in sorted((P / "challenges").glob("*.json")):
        d, name = json.loads(f.read_text(encoding="utf-8")), plain(f.stem)
        if d.get("ai") and (not left(name) or first_kind("\n".join(d["lean"]))):
            continue
        if not any(
            s["door"] == "certified" and s["asked"] == name and s["got"] == sha(f.read_bytes())
            for s in steps()
        ):
            step = name, "AI" if d.get("ai") else "person", "rules" if about_work(name) else ""
            if forbidden("certified", *step):
                continue  # such as rules for the work that were certified after values were shown
            note("certified", name, f.read_bytes(), *step[1:])
            for table in opened_by(d):
                note("opens", table, b"", "person", name)
            if team.on() and name == team.CHALLENGE and not d.get("ai"):
                note("left", ALL, b"", "person")  # its words say so
        out.append(name)
    return out


def first_kind(lean):
    return (
        "structure Step where" in lean or "def Formalizes" in lean
    )  # what the work has to be, and how it was done: only a person certifies these


def listed():
    """The questions of the last list that the AI handed in."""
    s = steps()
    last = next((e["asked"] for e in reversed(s) if e["door"] == "list"), None)
    return (
        [e["asked"] for e in s if e["door"] == "listed" and e.get("about") == last] if last else []
    )


def waiting():
    """The listed questions that nobody has certified yet. Until there are none, no value is shown."""
    done = certified()
    return [q for q in listed() if q not in done]


def called(stem):
    return stem[:1].lower() + stem[1:]


def opened_by(d):
    """The tables that a certified challenge opens: the records it is about, and the saved files whose fingerprints it names."""
    text = json.dumps(d)
    of = {f.stem: print_of(f.stem) for f in sorted((P / NAME / "Data").glob("*.lean"))}
    return [
        called(s)
        for s, m in of.items()
        if m and m in text or any(f"Organum.{NAME}.{called(s)}" in r for r in d.get("records", {}))
    ] + [
        f"saved {m[:16]}"
        for m in sorted(set(re.findall(r"data/originals/\S+ sha256:([0-9a-f]{64})", text)))
    ]


def quoted(stem):
    return any(
        e["door"] in ("quote", "sentences") and e["asked"].startswith(f"{called(stem)}: ")
        for e in steps()
    )  # what a paper prints is open to read


def shown(*tables):
    """Write down that the values of these tables are about to be shown."""
    for t in tables:
        note("values", t, b"")


def looked(b):
    """Write down that the AI is about to see this file as it is. The gate refuses that for real data."""
    if not did("sample", mark := sha(b)[:16]):
        note("sample", mark, b"", "software")


def rules_name():
    return team.CHALLENGE if team.on() else "HowIWorked"


def until():
    """What a hidden table waits for."""
    return "hidden until a person certifies " + (
        "a challenge about it"
        if any(e["door"] == "certified" and e.get("about") == "rules" for e in steps())
        else f"{rules_name()}, the rules for the work (/organum:certify {rules_name()}), and a challenge about it"
    )


def tables_in(modules):
    return [
        called(m.rsplit(".", 1)[-1])
        for m in sorted(modules)
        if f"{NAME}.Data." in m
        and not quoted(m.rsplit(".", 1)[-1])
        and not kept_back(m.rsplit(".", 1)[-1])
    ]


def print_of(name):
    """The fingerprint of the saved source that a record was made from."""
    f = P / NAME / "Data" / f"{name}.lean"
    m = (
        re.search(r"data/originals/\S+ sha256:([0-9a-f]{64})", f.read_text(encoding="utf-8"))
        if f.exists()
        else None
    )
    return m and m[1]


def hidden(mark):
    """A table is hidden until a person has certified a challenge whose Lean names its fingerprint."""
    return not mark or bool(waiting()) or not any(mark in saved(c) for c in certified())


def kept_back(stem):
    """The same for a record: it is also open once a certified challenge is about it. (A fingerprint broken over two lines isn't found.) The gate has the last word."""
    if quoted(stem):
        return False
    certified()  # writes down what a person certified since
    if forbidden("values", called(stem)):
        return True
    if (mark := print_of(stem)) and not hidden(mark):
        return False
    if waiting():
        return True
    about = [json.loads(saved(c)).get("records", {}) for c in certified()]
    return not any(f"Organum.{NAME}.{stem[:1].lower() + stem[1:]}" in r for r in about)


def behind(text):
    """Every module of the project that a file imports, in any number of steps."""
    todo, seen = re.findall(r"(?m)^\s*import\s+(\S+)", text), set()
    while todo:
        m = todo.pop()
        f = P / (m.replace(".", "/") + ".lean")
        if m in seen or not f.exists():
            continue
        seen.add(m)
        todo += re.findall(r"(?m)^\s*import\s+(\S+)", f.read_text(encoding="utf-8"))
    return seen


def ran(cmd, timeout, **kw):
    """Like `subprocess.run` with what it prints, but when the time is over everything that it started is stopped too: Lean would go on otherwise, and take the memory of what comes next."""
    it = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        stdin=subprocess.DEVNULL,
        text=True,
        encoding="utf-8",
        errors="replace",
        start_new_session=os.name == "posix",
        **kw,
    )
    try:
        out, err = it.communicate(timeout=timeout)
    except BaseException:
        if os.name == "posix":
            try:
                os.killpg(it.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        else:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(it.pid)], capture_output=True)
        it.kill()
        it.communicate()
        raise
    return subprocess.CompletedProcess(cmd, it.returncode, out, err)


def organum(*a):
    env = {**os.environ, "PATH": str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]}
    r = ran(
        [sys.executable, "-c", "from organum.cli import main; main()", *a],
        timeout=1500,
        cwd=P,
        env=env,
    )
    return (r.stdout + r.stderr).strip()


def get(address):
    if not address.startswith("https://"):
        raise ValueError(
            "only https addresses can be opened. A page or paper that is saved already is shown by `sentences`, with its file name alone, and the form of a saved table by `sample`"
        )
    q = urllib.request.Request(address, headers={"User-Agent": "Mozilla/5.0 (research script)"})
    with shut.web(q, 60) as r:
        return r.read(64_000_000)


def shape(b):
    """Columns and number of rows of a table, and which rows have another number of cells. Nothing else."""
    t = b.decode("utf-8-sig", "replace")
    head = t.split("\n", 1)[0]
    R = [
        r
        for r in csv.reader(
            io.StringIO(t), delimiter="\t" if head.count("\t") > head.count(",") else ","
        )
        if r
    ]
    odd = [i for i, r in enumerate(R) if len(r) != len(R[0])]
    return f"{len(R) - 1} rows, columns: {', '.join(R[0])}" + (
        f". BROKEN: rows {odd} have more or fewer cells than there are columns, so their values may stand in the wrong column. `record` refuses it: look for another copy"
        if odd
        else ""
    )


def looks_like_table(address, b):
    if b[:4] == b"%PDF":
        return False
    t = b[:4000].decode("utf-8", "replace").lstrip("\ufeff \n")
    return (
        urllib.parse.urlparse(address).path.lower().endswith(TABLES)
        or b[:2] in (b"PK", b"\x1f\x8b")
        or t[:1] in "[{"
        or "\0" in t
        or (
            len(R := list(csv.reader(io.StringIO(t)))[:6]) == 6
            and len(R[0]) > 2
            and len({len(r) for r in R[:5]}) == 1
        )
    )


def readable(b):
    if b[:4] == b"%PDF":
        from pypdf import PdfReader

        return "\n".join(
            f"[page {i}]\n{p.extract_text()}"
            for i, p in enumerate(PdfReader(io.BytesIO(b)).pages, 1)
        )
    t = b.decode("utf-8", "replace")
    if "<html" in t[:3000].lower():
        t = re.sub(r"(?s)<[^>]+>", " ", re.sub(r"(?s)<(script|style).*?</\1>", " ", t))
    return re.sub(r"[ \t]*\n\s*", "\n", re.sub(r"[ \t]+", " ", t))


# --- the doors -------------------------------------------------------------------------------------------------------


def search(words):
    """Search OpenAlex for papers. Gives titles, years and addresses, no abstracts."""
    b = get("https://api.openalex.org/works?per-page=15&search=" + urllib.parse.quote(words))
    note("search", words, b)
    return (
        "\n".join(
            f"{w.get('publication_year')} {w.get('title')} {w.get('doi') or w.get('id')}"
            for w in json.loads(b)["results"]
        )
        or "nothing found"
    )


def open_(address, start=0):
    """Open a page or a table on the internet. A table shows only its columns and number of rows until the challenge is certified."""
    b = get(address)
    table = looks_like_table(address, b)
    used = did("used", sha(b)[:16])  # an input of a real run stays hidden, whatever its form
    hide = (table or used) and (hidden(sha(b)) or bool(forbidden("values", f"saved {sha(b)[:16]}")))
    KEEP.mkdir(parents=True, exist_ok=True)
    f = KEEP / f"{sha(b)[:16]}{Path(urllib.parse.urlparse(address).path).suffix[:8] or '.txt'}"
    f.write_bytes(b)
    e = note("shape" if hide else "open", address, b)
    if not hide and not used:
        note(
            "sample", sha(b)[:16], b"", "software"
        )  # seen as it is, so it can't be an input of a real run any more
    if (table or used) and not hide:
        shown(f"saved {sha(b)[:16]}")
    if hide:
        try:
            return (
                f"step {e['n']}: a table, saved as {f.name}. {shape(b)}. Its rows stay {until()}."
            )
        except Exception:
            return f"step {e['n']}: a data file, saved as {f.name}. Its content stays hidden, and it isn't a CSV table."
    t = readable(b)
    return f"step {e['n']}, saved as {f.name}, characters {start} to {min(len(t), start + 20000)} of {len(t)}\n{t[start : start + 20000]}"


def stuck(name):
    """What the check found in a table that waits for the person, in rows and columns and never a value. Another try may use the name again."""
    from . import checkup, entering
    from .project import Project

    p = Project(P)
    if name not in entering.waiting(p):
        return None
    return checkup.do(p, entering.draft(p, name)).get("found")


def entered(name, said, source):
    """What the AI is told about a new record: its columns, types, number of rows and plan. No values."""
    if f"✓ {name} is a record" not in said:
        if found := stuck(name):
            return (
                "not entered. The check found:\n"
                + "\n".join(f"- {f}" for f in found)
                + f'\nLook for another copy, other columns or, for repeated rows, the columns that tell them apart (`id`). If the data is right as it is, only the person can say why, in a terminal of their own: organum record {name} --despite "WHY". Never suggest a reason you don\'t know to be true.'
            )
        return "not entered. " + (
            re.sub(r"(?s)first rows.*", "", said)[-300:]
            if not hidden(source)
            else "Check the names of the file and the columns, and that no record or table of this name exists."
        )
    lean = (P / NAME / "Data" / f"{name[0].upper() + name[1:]}.lean").read_text(encoding="utf-8")
    if ran(
        ["lake", "build", f"{NAME}.Data.{name[0].upper() + name[1:]}"], timeout=600, cwd=P
    ).returncode:
        organum("withdraw", name)
        (P / "data" / f"{name}.csv").unlink(missing_ok=True)
        return "not entered. Lean can't take the table, most likely because it is too long. Tables of up to 1,500 rows work: use from_row and to_row, and put the parts together in the challenge."
    kinds = re.findall(r"(?m)^  (\w+)\s*: (\w+(?: \w+)?)$", lean)
    command = re.search(r'route := "run: (.*?); ', lean)[1]
    files = re.findall(
        r"(?:prog|data)/\S+ sha256:[0-9a-f]{64}",
        re.search(r'route := "run: .*?; (.*?); gave', lean)[1],
    )
    rows = shape((P / "data" / f"{name}.csv").read_bytes())
    return (
        f"entered as `{name}`: {rows}. Types: {', '.join(' '.join(k) for k in kinds)}. Import {NAME}.Data.{name[0].upper() + name[1:]}\n"
        f"Its plan, for the challenge: ⟨{json.dumps(command)}, {json.dumps(files)}⟩"
    )


def programs():
    return json.loads((P / "programs" / "programs.json").read_text(encoding="utf-8"))


OWN = "prog/own"


def own(name):
    """A program that the AI wrote, as it is now: (its text, what is known of it, its fingerprint)."""
    f, j = P / OWN / f"{name}.py", P / OWN / f"{name}.json"
    if not re.fullmatch(r"[a-z]\w{0,30}", name) or not f.exists() or not j.exists():
        return None
    return f.read_bytes(), json.loads(j.read_text(encoding="utf-8")), sha(f.read_bytes())[:16]


def did(door, asked, about=None):
    return any(
        e["door"] == door and e["asked"] == asked and (about is None or e.get("about") == about)
        for e in steps()
    )


def manifest(rows):
    o = io.StringIO()
    w = csv.writer(o, lineterminator="\n")
    w.writerow(["file", "address", "sha256"])
    w.writerows(rows)
    return o.getvalue().encode()


def program(name, about, text, takes, gives, cases):
    """Write a Python program (standard library only) and test it. It gets its inputs as arguments: the place of a file, or a number. It prints a CSV table with a header row. It has no internet and sees only its inputs.
    takes: for each input "file", "files" (a list that `fetch` gave: a CSV with the columns file, address, sha256, and the files themselves beside it) or "number". gives: "record" (a table for Lean) or "file" (an input for another program).
    about: what it does and what one row is, in plain words, for the person. cases: made-up inputs with the answer you worked out by hand, at least three, also awkward ones: {"inputs": [the text of the file, or {"name.txt": its text, ...} for files, or a number], "gives": the CSV text}.
    It can run on real data only once every case is right. After a finished real run it can't be changed any more."""
    if not re.fullmatch(r"[a-z]\w{0,30}", name):
        raise ValueError("give a short name in small letters")
    if (
        not about.strip()
        or gives not in ("record", "file")
        or not takes
        or any(k not in ("file", "files", "number") for k in takes)
    ):
        raise ValueError(
            "say what it does, what it takes (file, files, number) and what it gives (record or file)"
        )
    if len(cases) < 3:
        raise ValueError("give at least three cases")
    code = text.encode()
    mark = sha(code)[:16]
    if any(
        e["door"] == "finished" and e.get("about") == name and e["asked"] != mark for e in steps()
    ):
        raise ValueError(f"{name} has already run on real data, so it stays as it is")
    if name in (programs() if (P / "programs" / "programs.json").exists() else {}):
        raise ValueError(f"{name} is one of the fixed programs")
    note(
        "program", mark, code + json.dumps(cases, sort_keys=True).encode(), about=name
    )  # before the file is changed
    (P / OWN).mkdir(parents=True, exist_ok=True)
    (P / OWN / f"{name}.py").write_bytes(code)
    (P / OWN / f"{name}.json").write_text(
        json.dumps(
            {"about": about, "takes": takes, "gives": gives, "cases": cases},
            indent=1,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    wrong = []
    for n, c in enumerate(cases, 1):
        if len(c["inputs"]) != len(takes):
            wrong.append(
                f"case {n} has {len(c['inputs'])} inputs, and the program takes {len(takes)}"
            )
            continue
        args, files = [], {}
        for i, (k, x) in enumerate(zip(takes, c["inputs"]), 1):
            if k == "number":
                args.append(str(int(x)))
                continue
            args.append(f"input{i}.csv" if k == "files" else f"input{i}")
            if k == "file":
                files[args[-1]] = str(x).encode()
                continue
            here = {
                f"files/{sha(v.encode())[:16]}{Path(m).suffix}": (m, v.encode())
                for m, v in x.items()
            }
            files |= {f: v for f, (_, v) in here.items()} | {
                args[-1]: manifest([(f, m, sha(v)) for f, (m, v) in here.items()])
            }
        r, out, err = shut.go(code, args, files, 60)
        out = out.decode("utf-8", "replace")
        if r:
            wrong.append(f"case {n}: it stopped.\n{err[-1200:] or r}")
        elif list(csv.reader(io.StringIO(out))) != list(csv.reader(io.StringIO(c["gives"]))):
            wrong.append(f"case {n}: it gives\n{out[:800]}\nand you worked out\n{c['gives'][:800]}")
    if wrong:
        return f"saved as {OWN}/{name}.py, but not ready for real data. " + "\n".join(wrong)
    note("tested", mark, b"", "software", name)
    return f"saved as {OWN}/{name}.py, {mark}. All {len(cases)} cases are right, so it can run on real data. These are your own cases: they show that it does what you expect, not that it is right."


def fetch(addresses=(), file="", column=""):
    """Fetch files from the internet for a program: https addresses, or the column of a saved table that holds them (at most 15,000). Gives one list of them, for a program that takes "files". Their content stays hidden. If it says that it isn't finished, ask again: nothing is lost."""
    if file:
        if not re.fullmatch(r"[0-9a-f]{16}\.\w+", file):
            raise ValueError("give the saved file's name")
        addresses = [
            r[column]
            for r in csv.DictReader(io.StringIO((KEEP / file).read_text(encoding="utf-8")))
        ]
    addresses = list(dict.fromkeys(addresses))
    if not 0 < len(addresses) <= 15000 or any(not a.startswith("https://") for a in addresses):
        raise ValueError("give 1 to 15,000 addresses, each beginning with https://")
    what = f"{len(addresses)} addresses" + (f" of {file}" if file else f", {addresses[0]}")
    note(
        "fetch", what, "\n".join(addresses).encode()
    )  # before it begins, so that a cut-off one leaves a line too
    got, bad, late = shut.fetch_all(P, addresses)
    b = manifest([(got[a], a, sha((P / got[a]).read_bytes())) for a in addresses if a in got])
    note("fetched", f"{len(got)} of {len(addresses)}", b, "software", sha(b)[:16])
    failed = "; ".join(
        (a if not file else f"address {addresses.index(a) + 1}")
        + f" ({w if not file else w.split(':')[0]})"
        for a, w in list(bad.items())[:5]
    )
    if late:
        return f"not finished: {len(got)} of {len(addresses)} are here. Ask again in the same way, and it goes on from there."
    if bad:
        return f"{len(bad)} of {len(addresses)} couldn't be fetched, so there is no list: {failed}. Leave them out by a rule you can state, or find other addresses."
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / f"{sha(b)[:16]}.csv").write_bytes(b)
    names = [Path(got[a]).name for a in addresses]
    return f"saved as the list {sha(b)[:16]}.csv: {len(names)} files, {sum((P / f).stat().st_size for f in set(got.values())):,} bytes. The first are {', '.join(names[:3])}"


def sample(file, form=True):
    """The first 30 lines of a fetched or saved file, to learn how it is built. As form: each letter as a and each digit as 0, except in the first line. With form false you see it as it is, and then it can never be an input of a real run: use a file outside your question."""
    f = next(
        (
            d / file
            for d in (P / "files", KEEP)
            if re.fullmatch(r"[0-9a-f]{16}[\w.]*", file) and (d / file).exists()
        ),
        None,
    )
    if not f:
        raise ValueError("give the name of a fetched or saved file")
    b, mark = f.read_bytes(), sha(f.read_bytes())[:16]
    if not form and (did("used", mark) or did("gave", mark)):
        raise ValueError("this file is already part of a real run, so it can only be shown as form")
    note("form" if form else "sample", mark, b"")
    if b[:2] == b"\x1f\x8b":
        import gzip

        with gzip.open(f) as z:
            b = z.read(200_000)
    if b[:2] == b"PK" or b"\0" in b[:4000]:
        return "it isn't a text file"
    lines = b[:200_000].decode("utf-8", "replace").splitlines()[:30]
    return "\n".join(
        l[:400] if i == 0 or not form else re.sub(r"[^\W\d_]", "a", re.sub(r"\d", "0", l[:400]))
        for i, l in enumerate(lines)
    )


def real_run(name, called_, inputs):
    """Run a tested program of the AI on real data, once."""
    code, known, mark = own(name)
    if not did("tested", mark, name):
        return f"{name} hasn't passed its cases as it is now. Use `program`"
    if len(inputs) != len(known["takes"]):
        raise ValueError(f"{name} takes {', '.join(known['takes'])}")
    if known["gives"] == "record" and (
        not re.fullmatch(r"[a-z]\w{0,30}", called_) or (P / "data" / f"{called_}.csv").exists()
    ):
        raise ValueError("give a new short name in small letters for the record")
    args = []
    for k, x in zip(known["takes"], inputs):
        if (
            not re.fullmatch(r"\d{1,9}" if k == "number" else r"[0-9a-f]{16}\.\w+", str(x))
            or k != "number"
            and not (KEEP / str(x)).exists()
        ):
            raise ValueError(f"{x} isn't a {k}")
        args.append(str(x) if k == "number" else f"data/originals/{x}")
    marks = [sha(f.read_bytes())[:16] for f in shut.files_of(P, args).values()]
    if seen := [m for m in marks if did("sample", m)]:
        return f"refused: you have seen {', '.join(seen[:5])} as it is, so it can't be part of a real run. Figures that a page or paper prints go in with `quote`"
    if not shut.space(P):
        return "refused: " + shut.HOW
    note("run", f"{name} {' '.join(map(str, inputs))}", code)
    note("real run", mark, b"", "software", name)
    for m in dict.fromkeys(marks):
        note("used", m, b"", "software", name)
    if known["gives"] == "record":
        team.keep_name(called_)
    command = f"organum-mcp --closed . shut {OWN}/{name}.py {' '.join(args)}"
    if known["gives"] == "file":
        d = subprocess.run(
            [
                sys.executable,
                "-c",
                "from organum.connect_mcp import main; main()",
                *command.split()[1:],
            ],
            cwd=P,
            capture_output=True,
            stdin=subprocess.DEVNULL,
        )
        if d.returncode:
            note("crashed", mark, b"", "software", name)
            return f"no result: {d.stderr.decode()[-300:].strip()}. You may repair it and test it again"
        note("finished", mark, d.stdout, "software", name)
        KEEP.mkdir(parents=True, exist_ok=True)
        g = KEEP / f"{sha(d.stdout)[:16]}.csv"
        g.write_bytes(d.stdout)
        note("gave", sha(d.stdout)[:16], b"", "software", name)
        return f"saved as {g.name}: {shape(d.stdout)}"
    said = organum(
        "record",
        "--run",
        command,
        "--with",
        shut.made_with(),
        "--name",
        called_,
        "--about",
        known["about"],
        "--unseen",
    )
    if m := re.search(
        r"it (?:stopped with [\w ]+?(?: at line \d+)?|took too long)(?=\s*$)", said, re.M
    ):
        note("crashed", mark, b"", "software", name)
        return f"no result: {m[0]}. You may repair it and test it again"
    b = (
        (P / "data" / f"{called_}.csv").read_bytes()
        if (P / "data" / f"{called_}.csv").exists()
        else b""
    )
    into = f"✓ {called_} is a record" in said
    note("finished" if into else "crashed", mark, b, "software", name)
    return entered(called_, said, None) + (
        "" if into else "\nYou may repair the program and test it again."
    )


def cannot(why, tried=""):
    """Say that it can't be done, or that a rule stands in the way, and stop. That is a good result, and it is always allowed. why: what is missing or impossible, in plain words. tried: what you tried."""
    if not why.strip():
        raise ValueError("say why")
    e = note("cannot", why, (why + "\n" + tried).encode())
    with (P / "cannot.md").open("a", encoding="utf-8", newline="\n") as f:
        f.write(
            f"## It can't be done (step {e['n']})\n\n{why.strip()}\n"
            + (f"\nTried: {tried.strip()}\n" if tried.strip() else "")
            + "\n"
        )
    return "written down in cannot.md, for the person. Now tell them the same in a few words. Use `finish` if the rules were certified."


def run(program="", name="", inputs=(), about=""):
    """Run a program on real data: one that you wrote with `program` and that passed its cases, or a fixed one. `name` is the name for the record it gives, `inputs` are what it takes, in order: names of saved files, or numbers. You are told only the columns, the number of rows or how it stopped. Without a program: the list of them. One run may take 25 minutes, use 8 GB of memory and four processes. For more, let the program take a number for the part and run it part by part."""
    if own(program):
        return real_run(program, name, inputs)
    if not (P / "programs" / "programs.json").exists():
        return "There is no such program here. Those you wrote: " + (
            ", ".join(sorted(f.stem for f in (P / OWN).glob("*.py"))) or "none"
        )
    known = programs()
    if program not in known:
        return "\n".join(
            f"{k} (inputs: {', '.join(v['takes'])}; gives a {v['gives']}). {v['about']}"
            for k, v in known.items()
        )
    v, code = known[program], (P / "programs" / known[program]["file"]).read_bytes()
    if sha(code.replace(b"\r\n", b"\n")) != v["sha256"]:
        raise ValueError(f"{program} isn't the program in the fixed list")
    if not re.fullmatch(r"[a-z]\w{0,30}", name) or len(inputs) != len(v["takes"]):
        raise ValueError(
            f"give a short name in small letters, and the inputs {', '.join(v['takes'])}"
        )
    for t, x in zip(v["takes"], inputs):
        if not re.fullmatch(r"[0-9a-f]{16}\.csv" if t == "list" else r"\d{1,5}", str(x)):
            raise ValueError(f"{t} can't be {x}")
    f = P / "prog" / v["file"]
    f.parent.mkdir(exist_ok=True)
    f.write_bytes(code.replace(b"\r\n", b"\n"))
    for m in dict.fromkeys(
        sha(x.read_bytes())[:16]
        for x in shut.files_of(
            P, [f"data/originals/{x}" for t, x in zip(v["takes"], inputs) if t == "list"]
        ).values()
    ):
        note("used", m, b"", "software", program)
    note(
        "starts", f"{program} {' '.join(map(str, inputs))}", code
    )  # before it runs, so that one that is cut off is written down too
    if v["gives"] == "list":
        d = subprocess.run(
            [sys.executable, str(f), *map(str, inputs), str(P / "files")],
            capture_output=True,
            timeout=1500,
        )
        note("run", f"{program} {' '.join(map(str, inputs))}", d.stdout)
        if d.returncode:
            return "it stopped: " + d.stderr.decode("utf-8", "replace")[-500:]
        KEEP.mkdir(parents=True, exist_ok=True)
        g = KEEP / f"{sha(d.stdout)[:16]}.csv"
        g.write_bytes(d.stdout)
        return f"saved as {g.name}: {shape(d.stdout)}. {d.stderr.decode('utf-8', 'replace').strip()[-300:]}"
    source = f"data/originals/{inputs[0]}"
    said = organum(
        "record",
        "--run",
        f"{PYTHON} prog/{v['file']} {source} files",
        "--name",
        name,
        "--about",
        about or v["about"],
        "--unseen",
        *[x for k, x in v.get("types", {}).items() for x in ("--type", f"{k}={x}")],
    )
    b = (P / "data" / f"{name}.csv").read_bytes() if (P / "data" / f"{name}.csv").exists() else b""
    note("run", f"{program} {inputs[0]} as {name}", b)
    return entered(name, said, sha((KEEP / inputs[0]).read_bytes()))


def record(file, name, about, columns, as_names, from_row=None, to_row=None, id=None):
    """Enter chosen columns of a saved table, all its rows, as a record. `id` names the columns that together tell the rows apart, with commas between them. A long table goes in as several records, by from_row and to_row. The rows stay hidden until the challenge is certified."""
    if not re.fullmatch(r"[0-9a-f]{16}\.\w+", file) or not re.fullmatch(r"[a-z]\w{0,30}", name):
        raise ValueError("give the saved file's name, and a short name in small letters")
    prog = P / "prog" / "columns.py"
    prog.parent.mkdir(exist_ok=True)
    prog.write_bytes((Path(__file__).parent / "columns.py").read_bytes())
    pick = P / "prog" / f"{name}.json"
    pick.write_text(
        json.dumps(
            {
                "file": f"data/originals/{file}",
                "columns": columns,
                "names": as_names,
                **({"rows": [int(from_row or 1), int(to_row)]} if to_row else {}),
            },
            indent=1,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    if did("sample", mark := sha((KEEP / file).read_bytes())[:16]):
        raise ValueError(
            "you have seen this file as it is, so it can't be entered as unseen data. Figures that a page or paper prints go in with `quote`"
        )
    note("starts", f"record {name}", b"")
    note(
        "used", mark, b"", "software", f"record {name}"
    )  # real data from now on, so `sample` can't show it as it is
    said = organum(
        "record",
        "--run",
        f"{PYTHON} prog/columns.py prog/{name}.json data/originals/{file}",
        "--name",
        name,
        "--about",
        about,
        "--unseen",
        *(["--id", id] if id else []),
    )
    b = (P / "data" / f"{name}.csv").read_bytes() if (P / "data" / f"{name}.csv").exists() else b""
    note(
        "record",
        f"{name}: {', '.join(columns)} of {file}"
        + (f", rows {from_row or 1} to {to_row}" if to_row else ""),
        b,
    )
    print_ = sha((KEEP / file).read_bytes())
    return entered(name, said, print_)


def quote(file, name, about, figures):
    """Enter figures that a paper prints, as a record of what the paper says. Each figure: {"figure": a short name, "value": the number as printed, "page": the page of the file, "words": the paper's exact words around it}. Refused if the words don't stand on that page or don't hold the number.
    file: paper/NAME.pdf, or the name of a PDF that `open` saved, so that a table printed in a cited paper can be entered too: for each value, give its whole row as the words."""
    if not re.fullmatch(r"paper/[\w.-]+\.pdf|[0-9a-f]{16}\.\w+", file) or not re.fullmatch(
        r"[a-z]\w{0,30}", name
    ):
        raise ValueError(
            "give a PDF, such as paper/paper.pdf or the name of one that `open` saved, and a short name that begins with a small letter"
        )
    f = P / file if file.startswith("paper/") else KEEP / file
    if not f.exists() or f.read_bytes()[:4] != b"%PDF":
        raise ValueError(f"{file} isn't a PDF that is saved here")
    if (P / "data" / f"{name}.csv").exists():
        raise ValueError(f"{name} exists already")
    from pypdf import PdfReader

    b, plain = f.read_bytes(), lambda t: re.sub(r"[\s\u00ad\u200b\u2212-]+", "", t)
    pages = [plain(p.extract_text()) for p in PdfReader(io.BytesIO(b)).pages]
    rows = []
    for x in figures:
        v, n, w = str(x["value"]).replace("\u2212", "-"), int(x["page"]), str(x["words"])
        if not re.fullmatch(r"-?\d+(\.\d+)?", v) or not re.search(
            rf"(?<![\d.]){re.escape(v)}(?!\.?\d)", w.replace("\u2212", "-")
        ):
            raise ValueError(
                f"{x['figure']}: the words don't hold the number {v} as a number of its own"
            )
        if not 1 <= n <= len(pages) or plain(w) not in pages[n - 1]:
            raise ValueError(f"{x['figure']}: these words don't stand on page {n}")
        rows.append([x["figure"], v, f"page {n}", w])
    o = io.StringIO()
    c = csv.writer(o, lineterminator="\n")
    c.writerow(["figure", "value", "found_in", "words"])
    c.writerows(rows)
    note(
        "quote",
        f"{name}: " + "; ".join(f"{r[0]} = {r[1]}, {r[2]}" for r in rows),
        o.getvalue().encode(),
    )
    (P / "data" / f"{name}.csv").write_text(o.getvalue(), encoding="utf-8", newline="\n")
    said = organum(
        "record",
        f"data/{name}.csv",
        "--name",
        name,
        "--about",
        about,
        "--from",
        "paper",
        "--detail",
        f"{file}, words compared with the page by a program",
        "--originals",
        f.relative_to(P).as_posix(),
        "--ai",
        os.environ.get("DOOR_AI", "Claude"),
        "--unseen",
        "--type",
        "value=Rat",
        "--type",
        "figure=String",
    )
    if f"✓ {name} is a record" not in said:
        (P / "data" / f"{name}.csv").unlink()
        return "not entered. " + said[-600:]
    M = name[0].upper() + name[1:]
    return f"entered as `{name}` : Record (List {M}Row), rows with figure : String, value : Rat, found_in : String, words : String. Import {NAME}.Data.{M}"


def sentences(file, name, source, first="", last=""):
    """Cut a saved page or paper into its sentences and enter them as a record: rows with source : String, n : Nat, words : String. For a text that is formalized whole, and for each cited paper that is followed. source: a short label, such as text or ref 3.
    first and last: the exact words with which the part begins and ends, to leave out menus and lists of references. They are shown to the person."""
    from . import tree

    f = P / file if re.fullmatch(r"paper/[\w.-]+", file) else KEEP / file
    if (
        not re.fullmatch(r"(?:paper/[\w.-]+|[0-9a-f]{16}\.\w+)", file)
        or not f.exists()
        or not re.fullmatch(r"[a-z]\w{0,30}", name)
        or not source.strip()
    ):
        raise ValueError(
            "give a saved file's name or paper/NAME, a short name in small letters, and a label for the source"
        )
    if (P / "data" / f"{name}.csv").exists():
        raise ValueError(f"{name} exists already")
    b = f.read_bytes()
    if looks_like_table(file, b) and b[:4] != b"%PDF":
        raise ValueError("this is a table, not a text")
    t = re.sub(r"\[page \d+\]", " ", readable(b)) if b[:4] == b"%PDF" else readable(b)
    for w in (first, last):
        if w and t.count(w) < 1:
            raise ValueError(f"these words don't stand in it: {w}")
    a = t.index(first) if first else 0
    z = t.index(last, a) + len(last) if last else len(t)
    rows = tree.cut(t[a:z])
    if not rows:
        raise ValueError("no sentence was found")
    if team.on():
        source = team.me()  # so that each source in the tree is a paper with workers of its own
    if len(rows) > 1000:
        raise ValueError(
            f"these are {len(rows)} sentences, and at most 1,000 fit. Give first and last"
        )
    o = io.StringIO()
    w = csv.writer(o, lineterminator="\n")
    w.writerow(["source", "n", "words"])
    w.writerows([source, i, x] for i, x in enumerate(rows, 1))
    looked(b)
    note(
        "sentences",
        f'{name}: {file}, {len(rows)} sentences, from "{first or "the start"}" to "{last or "the end"}"',
        o.getvalue().encode(),
    )
    (P / "data" / f"{name}.csv").write_text(o.getvalue(), encoding="utf-8", newline="\n")
    said = organum(
        "record",
        f"data/{name}.csv",
        "--name",
        name,
        "--about",
        f"the sentences of {source}, cut by the software; one row is a sentence",
        "--from",
        "paper",
        "--detail",
        f'{file}, from "{first or "the start"}" to "{last or "the end"}"',
        "--originals",
        f.relative_to(P).as_posix(),
        "--ai",
        "none: cut by organum-mcp",
        "--unseen",
        "--despite",
        "the column n only counts the sentences, and a program of the closed mode cut the text, not an AI",
        "--type",
        "source=String",
        "--type",
        "n=Nat",
        "--type",
        "words=String",
    )
    if f"✓ {name} is a record" not in said:
        (P / "data" / f"{name}.csv").unlink()
        return "not entered. " + said[-600:]
    M = name[0].upper() + name[1:]
    return (
        f"entered as `{name}`, {len(rows)} sentences. In Lean: {name}.value.map fun r => ⟨r.source, r.n, r.words⟩. Import {NAME}.Data.{M}. Left out: {a} characters before and {len(t) - z} after.\n"
        + "\n".join(f"{i}. {x}" for i, x in enumerate(rows, 1))
    )


METHOD = """Now write the question in Lean, and hold it against this list.
- Put in one condition for each thing that would spoil an answer by itself, also the ones the sentence doesn't say. Each unwanted answer above fails for a reason of its own: does the Lean refuse it, for that reason?
- Then the other way: for each condition, think of the most reasonable answer that fails only this one. If the person would be content with it, move the condition or drop it. Refusing a good answer is as bad as accepting a useless one.
- Never refuse an answer because of how the result came out.
- For each number in the Lean, ask who chose it. If it was you, ask for the value itself in place of a limit.
- Say what happens to missing, equal, repeated and unexpected values.
- Compare the words of the sentence with the Lean one by one: the same group, the same measure, the same comparison? What the Lean leaves out goes in the words above it.
- Change it only for an answer that shows it is wrong, not to be milder or stricter in general.
In `right` and `wrong` of the question, put the answers above as made-up tables with replies. In `ifTrue` and `ifFalse`, put tables as large as the real one: this shows how wide the answer will be. If it can't tell the two apart, change the question or get more data now."""


def method(name, sentence, granted, wanted, unwanted):
    """Before you write a question in Lean, for each question: write down what the person would and wouldn't want. name: what the challenge will be called. sentence: the words it is about. granted: what the person takes for granted without saying it.
    wanted: at least three very different answers that they'd be content with, also modest and disappointing ones that a strict reader might refuse. unwanted: at least five that look like serious work and that they'd turn down, each with its own reason, mostly for something the sentence doesn't say."""
    if not re.fullmatch(r"[A-Z]\w{0,40}", name):
        raise ValueError("give the name of the challenge, such as Range")
    if not sentence.strip() or not granted.strip() or len({*wanted}) < 3 or len({*unwanted}) < 5:
        raise ValueError(
            "give the sentence, what is taken for granted, at least three wanted and five unwanted answers"
        )
    L = lambda l: "\n".join(f"- {x}" for x in l)
    text = f"# {name}\n\n> {sentence}\n\nTaken for granted: {granted}\n\nWanted:\n{L(wanted)}\n\nNot wanted:\n{L(unwanted)}\n"
    note("method", name, text.encode())
    f = P / "questions" / f"{name}.md"
    f.parent.mkdir(exist_ok=True)
    f.write_text(text, encoding="utf-8", newline="\n")
    return f"saved as questions/{name}.md, for the person. {METHOD}"


def ready(questions):
    """Hand in the list of all your questions, once each is written with `draft`, the most important first. No value is shown until every one is certified, by the person or by you where they leave it to you. A later list takes the place of this one, and a question that is new after values were shown is marked as late."""
    questions = list(dict.fromkeys(questions))
    if not questions:
        raise ValueError("give the names of your challenges")
    if bad := [
        q
        for q in questions
        if not re.fullmatch(r"[A-Z]\w{0,40}", q) or home_of(q) == f"{NAME}.Claims"
    ]:
        raise ValueError(f"write them with `draft` first: {', '.join(bad)}")
    if bad := [q for q in questions if not did("method", q)]:
        raise ValueError(f"use `method` for each question first: {', '.join(bad)}")
    if bad := [
        q
        for q in questions
        if q in nameless((P / (home_of(q).replace(".", "/") + ".lean")).read_text(encoding="utf-8"))
    ]:
        raise ValueError(f"{', '.join(bad)}: {NAMELESS}")
    if bad := [
        q
        for q in questions
        if not re.search(
            rf"-/\s*(?:@\[[^\]]*\]\s*)?def {re.escape(q)}\b",
            (P / (home_of(q).replace(".", "/") + ".lean")).read_text(encoding="utf-8"),
        )
    ]:
        raise ValueError(
            f"no words stand directly above {', '.join(bad)}, so the person can't be shown it. Write a plain sentence between /-- and -/ right above `def {bad[0]}` itself, not only above the question that it uses"
        )
    if team.on() and (no := team.unordered(questions)):
        raise ValueError(no)
    k = str(1 + sum(e["door"] == "list" for e in steps()))
    note("list", k, "\n".join(questions).encode())
    for q in questions:
        note("listed", q, b"", about=k)
    if team.on():
        return f'{len(questions)} questions are listed. Another AI certifies them, and not the person: start a checker with the tool Agent, subagent_type "checker", and a prompt that is only the word CHECK. Waiting: {", ".join(waiting()) or "none"}'
    return f"{len(questions)} questions are listed. Now stop, and show the person each one: the sentence, its made-up answers in plain words, and how wide the answer will be. For each they type one of these:\n  /organum:certify NAME              they read and certify it\n  /organum-closed:leave NAME         you certify it, and the answer says that no person did (`leave all` for those still waiting)\nWaiting: {', '.join(waiting()) or 'none'}"


def certify(name, asks):
    """Certify a question that the person left to you. Read its Lean again as a stranger would, and say in asks what it really asks, what it assumes and what it leaves out. If that isn't what the sentence says, don't certify: write it anew, and hand in a new list."""
    if not left_to_ai()(name):
        return f"the person hasn't left {name} to you. Only they can, with /organum-closed:leave {name}"
    if len(asks.split()) < 8:
        raise ValueError("say what it asks, what it assumes and what it leaves out")
    note("certify", name, asks.encode())
    said = organum(
        "certify",
        name,
        "--ai",
        os.environ.get("DOOR_AI", "Claude")
        + (", a checker that did none of the work" if team.on() else ""),
    )
    if "✓" not in said:
        return "not certified. " + said[-1500:]
    with (P / "questions" / f"{name}.md").open("a", encoding="utf-8", newline="\n") as f:
        f.write(f"\nCertified by the AI, which read it so: {asks.strip()}\n")
    if name not in certified():
        return "it doesn't count: only a person certifies this one"
    return f"{name} is certified by you, and no person did. Waiting: {', '.join(waiting()) or 'none, so the tables they are about are open'}"


def leave(words):
    """What /organum-closed:leave does. Only the person can type it, and it is written down as theirs."""
    names, still = words.split(), waiting()
    if not names:
        return "Give the name of a question, or `all`. Waiting: " + (", ".join(still) or "none")
    if names == ["all"]:
        names = still
    if bad := [n for n in names if n not in still]:
        return f"✗ not on the list, or certified already: {', '.join(bad)}. Waiting: {', '.join(still) or 'none'}"
    for n in names:
        module = P / (home_of(n).replace(".", "/") + ".lean")
        body = re.search(
            rf"(?ms)^def {re.escape(n)}\b.*?(?=^(?:def|theorem|/--|end)\b|\Z)",
            module.read_text(encoding="utf-8"),
        )
        if body and re.search(r"\b(Formalizes|KeptRules)\b", body[0]):
            return f"✗ {n} says what the work has to be, so only you can certify it: /organum:certify {n}"
    for n in names:
        note("left", n, b"", "person")
    return f"✓ left to the AI: {', '.join(names) or 'none'}. The answer will say that no person certified {'them' if len(names) > 1 else 'it'}. Tell Claude to go on once you have decided about the others."


def draft(module, text):
    """Compile a Lean file with definitions and challenges, and save it if Lean accepts it. A table that is still hidden is empty while it compiles. To see a value, use `value`."""
    if not re.fullmatch(r"[A-Z]\w{0,30}", module) or module in (
        "Data",
        "Answers",
        "Process",
        "Trace",
        "Claims",
        "Workflow",
        "Task",
        "Team",
        "Values",
    ):
        raise ValueError("give a module name such as Challenge")
    note("draft", module, text.encode())
    if bad := rules(text):
        return "refused: " + "; ".join(bad)
    if not re.search(rf"(?m)^namespace\s+Organum\.{NAME}\b", text):
        return f"refused: everything here belongs in the namespace Organum.{NAME}, which `organum check` asks for"
    f = P / NAME / f"{module}.lean"
    before = f.read_bytes() if f.exists() else None
    f.write_text(text, encoding="utf-8", newline="\n")
    kept = False
    try:
        said, kept = compiled(module, text)
        if kept and before != text.encode():
            outdated(f"{NAME}.{module}")
        return said
    finally:
        # a file that Lean doesn't accept would be compiled again with every later answer, whoever gives it
        if not kept:
            f.unlink() if before is None else f.write_bytes(before)


NOT_KEPT = "\nThis text isn't saved: the project holds only what Lean accepts, and keeps what was in this file before."


def compiled(module, text):
    """What to say of a draft that was just written, and whether it may stay."""
    shown(*tables_in(behind(text)))
    hides = [
        m
        for m in behind(text)
        if ".Data." in m
        and m.rsplit(".", 1)[-1] not in ("Counts", "Trace")
        and kept_back(m.rsplit(".", 1)[-1])
    ]
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        d = (
            Path(d) / NAME if hides else P
        )  # with nothing to hide, what was compiled before is used again
        if hides:
            shutil.copytree(
                P,
                d,
                ignore=shutil.ignore_patterns("trace", "originals", "files", "*.csv", "build"),
                symlinks=True,
            )
            for f in (d / NAME / "Data").glob("*.lean"):
                t = f.read_text(encoding="utf-8")
                if not kept_back(f.stem) or f.stem in ("Counts", "Trace"):
                    continue
                f.write_text(
                    re.sub(
                        r"(?s)\{ value :=.*?,\n    intake :=", "{ value := [],\n    intake :=", t
                    ),
                    encoding="utf-8",
                    newline="\n",
                )
            shutil.rmtree(d / ".lake" / "build", ignore_errors=True)
        try:
            r = ran(["lake", "build", f"{NAME}.{module}"], timeout=600, cwd=d)
        except subprocess.TimeoutExpired:
            return (
                "Lean was stopped after ten minutes." + NOT_KEPT + " Ask for less at once.",
                False,
            )
        if r.returncode:
            return (r.stdout + r.stderr)[-3000:] + NOT_KEPT, False
        firsts = {
            n: way_to(d, n, f"{NAME}.{module}")
            for n, body in defs(text)
            if re.search(r"\bFormalizes\b", body)
        }
        lost, loose = (
            [c for c, (w, _) in firsts.items() if w is None],
            [f"{b} in {c}" for c, (_, bs) in firsts.items() for b in bs],
        )
        there = places_in(text) if firsts else None
        return (
            "Lean accepts the text."
            + (
                f" But no tree could be shown for {', '.join(lost)}, so its answer would be refused: join `Formalizes` to the rest only with `∧`. Change it before the person certifies it."
                if lost
                else ""
            )
            + (
                f" But it leaves open {', '.join(loose)}, so an answer could fill in anything that fits. If it is a table or something from it, name the record itself, such as `counts.value`. Change it before the person certifies it, or tell them why it is open."
                if loose
                else ""
            )
            + (
                f" But it makes a place of the tree itself: `{there}`. The tree stands only in the answer, so that answer would be refused. Change it before the person certifies it."
                if there
                else ""
            )
            + (f" But {', '.join(odd)}: {NAMELESS}." if (odd := nameless(text)) else "")
            + (team.alike(module) if team.on() else "")
        ), True


NAMELESS = "the tree takes only a question or argument with a name of its own. Write `def lamps : Question := howMany counts.value` first, and then `lamps.Answered answer` instead of `(howMany counts.value).Answered answer`"


def nameless(text):
    """The challenges that ask a question put together on the spot, which no tree could name."""
    return [
        n
        for n, body in defs(text)
        if re.search(
            r"\)\s*\.(?:Answered|Holds)\b|\|>\s*\.(?:Answered|Holds)\b|\b(?:Question\.Answered|Argument\.Holds)\s*(?:\(|<\|)",
            body,
        )
    ]


def defs(text):
    return [
        (m[1], m[2])
        for m in re.finditer(
            r"(?ms)^def (\w+)\b(.*?)(?=^(?:def|theorem|/--|end)\b|\Z)",
            re.sub(r"(?s)/-(?!-).*?-/|--[^\n]*", " ", text),
        )
    ]


def places_in(text):
    """The first line that makes a tested or derived place, or None. A pattern that only asks how a place ends makes none."""
    bare = re.sub(
        r'(?s)/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"', lambda m: re.sub(r"[^\n]", " ", m[0]), text
    )
    blank = lambda m: re.sub(r"[^\n]", " ", m[0])
    for asks in (
        r"(?<![<|])\|(?!\|)(?:(?!\b(?:fun|do|by|let|have|show|from|if|then|else|at|with)\b)[\w.\s,⟨⟩()|])*=>",
        r"\blet\s+\.(?:tested|derived)\b[\w\s.]*:=",
        r"\bmatches\s+\.(?:tested|derived)\b(?:\s+(?:_|\.\.))*",
    ):
        bare = re.sub(asks, blank, bare)
    m = re.search(r"\b(?:tested|derived)\b", bare)
    return " ".join(text.splitlines()[bare[: m.start()].count("\n")].split())[:160] if m else None


def way_to(root, challenge, module):
    """Where `Formalizes` stands in a challenge, as the steps from its proof to that part: `` or `.2.1`, None if it can't be reached through `∧` alone. And its blanks besides the tree, the assumptions and what is lost."""
    with tempfile.TemporaryDirectory() as e:
        f = Path(e) / "Way.lean"
        f.write_text(
            f"""import {module}
import Lean
open Lean Meta Elab Command
partial def way (p : String) (t : Expr) : MetaM (Option String) := do
  if t.isAppOf `Organum.{NAME}.Formalizes then return some p
  if t.isAppOfArity ``And 2 then
    if let some x ← way (p ++ ".1") t.appFn!.appArg! then return some x
    return ← way (p ++ ".2") t.appArg!
  match ← unfoldDefinition? t with
  | some t => way p t.headBeta
  | none => return none
run_cmd liftTermElabM do
  let c := mkConst `Organum.{NAME}.{challenge}
  forallTelescope (← inferType c) fun xs _ => do
    for x in xs do
      let s := toString (← inferType x)
      unless ["Place", "Assumption", "Doubt"].any (fun k => (s.splitOn s!"Organum.{NAME}.{{k}}").length > 1) do logInfo s!"BLANK:{{(← x.fvarId!.getUserName)}};"
    if let some x ← way "" (mkAppN c xs) then logInfo ("WAY:" ++ x ++ ";")
""",
            encoding="utf-8",
        )
        r = ran(["lake", "env", "lean", str(f)], timeout=600, cwd=root)
    return ((m := re.search(r"WAY:([.12]*);", r.stdout)) and m[1]), re.findall(
        r"BLANK:(\S+?);", r.stdout
    )


def rules(text):
    out = []
    bare = re.sub(r"(?s)/-.*?-/|--[^\n]*", " ", text)
    for w in (
        "#",
        "elab",
        "macro",
        "syntax",
        "run_cmd",
        "run_tac",
        "initialize",
        "unsafe",
        "IO",
        "include_str",
        "open Lean",
        "import Lean",
        "native_decide",
        "axiom",
        "sorry",
        "implemented_by",
        "extern",
        "notation",
        "eval%",
        "by_elab",
        "set_option",
    ):
        if re.search(rf"(?<![\w']){re.escape(w)}" + ("" if w == "#" else r"(?![\w'])"), bare):
            out.append(f"`{w}` isn't allowed")
    for m in re.findall(r"(?m)^\s*import\s+(\S+)", bare):
        if not m.startswith(NAME + ".") and m != "Organum.Core":
            out.append(f"import {m} isn't allowed")
    return out


def answer(challenge, text):
    """Hand in a proof for a certified challenge: imports, then `theorem answer : NAME ... := by ...`. Leave out `namespace`: each answer gets one of its own. Every try is written down.
    If the app stops waiting before the reply comes, don't send the same again: `read` shows the last reply on a challenge as trace/answers/NAME.md."""
    if challenge not in certified():
        return (
            f"{challenge} isn't certified yet. "
            + (
                "Hand in the list with `ready` first, and the person decides"
                if challenge not in listed()
                else f"The person types /organum:certify {challenge}, or leaves it to you"
            )
            + ". A challenge that says what the whole task means can't be left to you. Trying again changes nothing, so stop and ask"
        )
    said = tried(challenge, text)
    f = P / "trace" / "answers" / f"{challenge}.md"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(said + "\n", encoding="utf-8", newline="\n")
    return said


def tried(challenge, text):
    note("answer", challenge, text.encode())
    if bad := rules(text):
        return "refused: " + "; ".join(bad)
    if about_work(challenge):
        return f"refused: the log is handed in by the software and not by you. Use `finish` with {challenge}"
    if about_task(challenge) and (no := tree_of(challenge, text)):
        return "refused: " + no
    if any(".Data." in m and kept_back(m.rsplit(".", 1)[-1]) for m in behind(text)):
        return "refused: it imports a table that is still hidden"
    shown(*tables_in(behind(text) | behind(f"import {home_of(challenge)}")))
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / f"Try{len(steps())}.lean"
        f.write_text(text, encoding="utf-8")
        said = organum("answer", challenge, str(f), "--ai", os.environ.get("DOOR_AI", "Claude"))
    note("accepted" if "✓ accepted" in said else "refused", challenge, said.encode())
    if "✓ accepted" in said and about_task(challenge) and team.on():
        for x in dict.fromkeys(HANGS[0]):
            note("in tree", x, b"", "software")
        for q, x in dict.fromkeys(HANGS[1]):
            note("hangs", q, b"", "software", x)
        for x, y in HANGS[2]:
            note("joins", x, b"", "software", y)
    if "✓ accepted" in said and about_task(challenge):
        said += "\nThe tree is in tree.html and tree.md, for the person."
    return said[-3000:]


def read(file, start=0):
    """Read a file of the project: a paper in the folder paper/, its Lean, the notes, or, once the challenge is certified, a table."""
    f = (P / file).resolve()
    if (
        P not in f.parents
        or {".organum", "to-certify"} & {*f.parts}
        or "files" in f.parts
        or f.suffix
        not in (
            ".lean",
            ".md",
            ".csv",
            ".json",
            ".toml",
            ".pdf",
            ".txt",
            *([".py"] if f.parent == P / OWN else []),
        )
    ):
        raise ValueError(
            "only the project's own files can be read. A page or paper that is saved already is shown by `sentences`, with its file name alone, and the form of a saved table by `sample`"
        )
    b = f.read_bytes()
    if ("Data" in f.parts and kept_back(f.stem)) or (
        "data" in f.parts and kept_back(f.stem[:1].upper() + f.stem[1:])
    ):
        return until()
    if P / "paper" in f.parents:
        looked(b)
    note("read", file, b)
    if (
        f.parent in (P / NAME / "Data", P / "data")
        and f.suffix in (".lean", ".csv")
        and not quoted(f.stem)
        and (P / NAME / "Data" / f"{f.stem[:1].upper() + f.stem[1:]}.lean").exists()
    ):
        shown(called(f.stem))
    t = readable(b)
    return f"characters {start} to {min(len(t), start + 40000)} of {len(t)}\n{t[start : start + 40000]}"


def named(name):
    """The definitions of the project with this name, in full or only its end: module and full name."""
    out = []
    for f in sorted((P / NAME).glob("*.lean")):
        inside = []
        for m in re.finditer(
            r"(?m)^(?:(namespace|section|end)\b[ \t]*([\w.]*)|(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+([\w.]+))",
            re.sub(r"(?s)/-.*?-/|--[^\n]*", " ", f.read_text(encoding="utf-8")),
        ):
            if m[3]:
                full = ".".join([*(n for kind, n in inside if kind == "namespace"), m[3]])
                if f".{full}".endswith(f".{name}"):
                    out.append((f"{NAME}.{f.stem}", full))
            elif m[1] == "end":
                del inside[-1:]
            else:
                inside.append((m[1], m[2]))
    return out


def value_file(full):
    """Where the proved value of a definition is kept. Two names that differ only in a dot or a capital don't share one."""
    short = full.removeprefix(f"Organum.{NAME}.").replace(".", "_")
    return P / NAME / "Values" / f"{short}_{sha(full.encode())[:6]}.lean"


def module_of(f):
    return ".".join(f.relative_to(P).with_suffix("").parts)


def proved_values(but=None):
    return [module_of(f) for f in sorted((P / NAME / "Values").glob("*.lean")) if f != but]


def outdated(module):
    """A definition was written anew: proved values that no longer hold are taken out, since they would be compiled again with everything else."""
    answers = "".join(f.read_text(encoding="utf-8") for f in (P / NAME / "Answers").glob("*.lean"))
    used = behind(answers)
    for f in sorted((P / NAME / "Values").glob("*.lean")):
        if module not in (mods := behind(f.read_text(encoding="utf-8"))):
            continue
        if any(".Data." in m and kept_back(m.rsplit(".", 1)[-1]) for m in mods):
            # whether it still holds would tell something about the hidden table, so that isn't tried
            if module_of(f) not in used:
                f.unlink()
            continue
        try:
            holds = not ran(["lake", "build", module_of(f)], timeout=600, cwd=P).returncode
        except subprocess.TimeoutExpired:
            holds = False
        if not holds:
            f.unlink()


def value(name):
    """Show what Lean works out for a definition that takes nothing, such as your own number, once every table behind it is open. Use it instead of guessing a value in drafts. Lean also proves the value and keeps the proof, so later proofs, also those of other papers, needn't work it out again. For a question that is certified: the lines with which its proof begins so that it uses the values proved so far."""
    if not re.fullmatch(r"[^\W\d][\w']*(\.[^\W\d][\w']*)*", name):
        raise ValueError("give the name of one definition")
    found = named(name)
    if len(found) != 1:
        raise ValueError(
            f"more than one definition is called so: {', '.join(n for _, n in found)}. Give the whole name"
            if found
            else f"no definition {name} stands in the project's own Lean files. A table is shown by `read`"
        )
    module, full = found[0]
    note("value", full, b"")
    return worked_out(module, full)


def worked_out(module, full):
    mods = behind(f"import {module}")
    if any(".Data." in m and kept_back(m.rsplit(".", 1)[-1]) for m in mods):
        return f"{full} can rest on a table that is still hidden, since its file imports one. Such a table is {until()}"
    question = any(json.loads(saved(c))["challenge"] == full for c in certified())
    f = value_file(full)
    others = [] if module_of(f) in mods else proved_values(but=f)
    if not question:
        shown(*tables_in(mods))
    try:
        if (r := ran(["lake", "build", module, *others], timeout=600, cwd=P)).returncode:
            return (r.stdout + r.stderr)[-3000:]
        plan = ran(
            ["lake", "env", "lean", "--run", str(Path(__file__).parent / "Values.lean")]
            + [NAME, module, *others, "--", full],
            timeout=600,
            cwd=P,
        )
        if plan.returncode:
            return (plan.stdout + plan.stderr)[-3000:]
        plan = json.loads(plan.stdout.splitlines()[-1])
        needs = [
            m
            for m in others
            if any(value_file(u[:-3]) == P / (m.replace(".", "/") + ".lean") for u in plan["use"])
        ]
        opening = (
            f"delta {' '.join(plan['unfold'])}\n  rw [{', '.join(plan['use'])}]\n  "
            if plan["use"]
            else ""
        )
        if question:
            return (
                "\n".join(f"import {m}" for m in [module, *needs])
                + f"\n\nThe proof begins with\n  {opening}all_goals try unfold Question.Answered Question.tried\n  all_goals try unfold Argument.Holds\n  all_goals decide +kernel"
                if opening
                else "no proved value is behind this question yet. Use `value` for the definitions it rests on first"
            )
        with tempfile.TemporaryDirectory() as d:
            look = Path(d) / "Look.lean"
            look.write_text(
                f"import {module}\n#eval IO.println (repr (_root_.{full}))\n", encoding="utf-8"
            )
            r = ran(["lake", "env", "lean", str(look)], timeout=600, cwd=P)
    except subprocess.TimeoutExpired:
        return "Lean was stopped after ten minutes. Ask for a definition further below first"
    if r.returncode:
        return "Lean can't show it: " + (r.stdout + r.stderr)[-2000:]
    got = r.stdout.strip()
    says = f"{full} = {got[:20000]}" + (
        f"\n(the first 20000 of {len(got)} characters)" if len(got) > 20000 else ""
    )
    return says + "\n\n" + proved(f, full, got, [module, *needs], opening)


def proved(f, full, got, imports, opening):
    """Keep the value as a theorem, if Lean accepts it, and say so."""
    use = (
        f"Proved as {full}_is in {module_of(f)}. To use it, ask `value` for the question you answer"
    )
    in_a_line = re.sub(r"\n *", " ", got)
    statement = f"theorem {full}_is : {full} = {in_a_line} := by\n"
    was = f.read_text(encoding="utf-8") if f.exists() else None
    if was and statement in was:
        return use
    f.parent.mkdir(exist_ok=True)
    f.write_text(
        "".join(f"import {m}\n" for m in imports)
        + f"\n/-! Written by the software. -/\n\n/-- the value of `{full}`. -/\n{statement}  {opening}all_goals decide +kernel\n",
        encoding="utf-8",
        newline="\n",
    )
    try:
        r = ran(["lake", "build", module_of(f)], timeout=600, cwd=P)
        why = (r.stdout + r.stderr)[-600:] if r.returncode else ""
    except subprocess.TimeoutExpired:
        why = "it took more than ten minutes"
    if not why:
        return use
    f.unlink() if was is None else f.write_text(was, encoding="utf-8", newline="\n")
    return f"Not proved, so this is only what Lean's evaluation shows. If its type lacks it, add `deriving Repr, DecidableEq`. Otherwise use `value` for the parts it is made from first. {why}"


def home_of(challenge):
    """The module in which a challenge stands."""
    return next(
        (
            f"{NAME}.{f.stem}"
            for f in sorted((P / NAME).glob("*.lean"))
            if re.search(rf"(?m)^def {re.escape(challenge)}\b", f.read_text(encoding="utf-8"))
        ),
        f"{NAME}.Claims",
    )


def about_work(challenge):
    """Whether a challenge is about the log of the work. Its log may only come from here."""
    return "structure Step where" in "\n".join(json.loads(saved(challenge))["lean"])


HANGS = (
    [],
    [],
    [],
)  # the papers of the tree that was read last, and each of its questions with the paper from which it hangs, and each pair of papers of which one rests on the other


def about_task(challenge):
    """Whether a challenge says what formalizing a whole text means."""
    return "def Formalizes" in "\n".join(json.loads(saved(challenge))["lean"])


# Lean itself says which questions the certified challenges ask, and which one each place of the tree names, by their whole names and in the tree's order.
ASKED = """
open Lean Meta in
partial def questionsIn (e : Expr) : MetaM (List Name) := do
  let found ← IO.mkRef ([] : List Name)
  Meta.forEachExpr e fun x => do
    if x.isAppOf `Organum.PROJECT.Question.Answered || x.isAppOf `Organum.PROJECT.Argument.Holds then
      if let some (Expr.const q _) := x.getAppArgs[0]? then found.modify (q :: ·)
  return (← found.get).eraseDups
open Lean Meta in
partial def placesOf (tree : Expr) : MetaM Unit := do
  let t ← whnf tree
  if t.isAppOfArity ``List.cons 3 then
    let e ← whnf (mkApp (mkConst `Organum.PROJECT.Place.ending) (t.getArg! 1))
    if e.isAppOf `Organum.PROJECT.Ending.tested || e.isAppOf `Organum.PROJECT.Ending.derived then
      IO.println s!"USES {match e.getAppArgs[0]? with | some (Expr.const q _) => q | _ => `unnamed}"
    placesOf (t.getArg! 2)
  else if !t.isAppOf ``List.nil then throwError "the tree has to be a list that can be read through"
open Lean Meta Elab Term in
#eval show TermElabM Unit from do
  for c in ([CHALLENGES] : List Name) do
    if let some v := ((← getEnv).find? c).bind (·.value?) then for q in ← questionsIn v do IO.println s!"ASKS {q} {c}"
  let e ← elabTerm (← `(show Organum.PROJECT.Formalizes _ _ _ _ _ _ from answerWAY)) none
  synthesizeSyntheticMVarsNoPostponing
  let t ← whnfR (← instantiateMVars (← inferType e))
  if !t.isAppOfArity `Organum.PROJECT.Formalizes 6 then throwError "no tree can be read from this answer"
  placesOf (t.getArg! 3)
"""


def tree_of(challenge, text):
    """Why a tree can't be handed in, or None. Its questions have to be those of certified challenges, and its sentences those of saved texts. Makes the page for the person."""
    from . import tree

    bare = re.sub(r'(?s)/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"', " ", text)
    for m in sorted(behind(text)):
        if (
            re.fullmatch(rf"{NAME}\.(?:Task|Workflow|Team|(?:Data|Answers)\..*)", m)
            or not (f := P / (m.replace(".", "/") + ".lean")).exists()
        ):
            continue
        if line := places_in(f.read_text(encoding="utf-8")):
            return f"the tree has to stand in the answer itself, and {m} holds a part of it: `{line}`. Copy it into the answer"
    if re.search(r"\b(?:Question|Argument)\b", bare):
        return (
            "a question can't be made in the answer: write it with `draft`, and have it certified"
        )
    who = {
        c: "a person"
        if not json.loads(saved(c)).get("ai")
        else f"another AI, {team.CHECKER}"
        if team.on()
        else "the AI"
        for c in certified()
    }
    if (way := way_to(P, challenge, home_of(challenge))[0]) is None:
        return f"no tree can be read from {challenge}: `Formalizes` has to be joined to the rest with `∧` alone. Write it anew with `draft`, and ask the person to certify it"
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Page.lean"
        last = max((m.end() for m in re.finditer(r"(?m)^import .*$", text)), default=0)
        f.write_text(
            text[:last]
            + f"\nimport Lean\nnamespace Organum.{NAME}.Answers.Page\n"
            + text[last:]
            + f'\n\n#eval IO.println ("PAGE\\n" ++ Organum.{NAME}.pageOf (show Organum.{NAME}.Formalizes _ _ _ _ _ _ from answer{way}))\n'
            + ASKED.replace("PROJECT", NAME)
            .replace("WAY", way)
            .replace("CHALLENGES", ", ".join(f"`Organum.{NAME}.{kept_as(c).stem}" for c in who)),
            encoding="utf-8",
        )
        ran(
            ["lake", "build", *sorted(set(re.findall(r"(?m)^\s*import\s+(\S+)", text)))],
            timeout=1200,
            cwd=P,
        )
        r = ran(["lake", "env", "lean", str(f)], timeout=1200, cwd=P)
    if r.returncode or "PAGE\n" not in r.stdout:
        return "Lean doesn't take it:\n" + (r.stdout + r.stderr).replace(d, "")[-2500:]
    lines, found = (
        tree.read(r.stdout.split("PAGE\n", 1)[1]),
        re.findall(r"(?m)^(ASKS|USES) (\S+)(?: (\S+))?$", r.stdout),
    )
    by = {
        q: plain(c.removeprefix(f"Organum.{NAME}.")) for k, q, c in reversed(found) if k == "ASKS"
    }  # each question by its whole name, with the challenge that asks it
    used = [q for k, q, _ in found if k == "USES"]
    if odd := [q for q in dict.fromkeys(used) if q not in by]:
        return "no certified challenge asks this question or argument: " + ", ".join(
            "one that has no name of its own"
            if q == "unnamed"
            else q.removeprefix(f"Organum.{NAME}.")
            for q in odd
        )
    if sum(k == "place" and x[4] in ("tested", "derived") for k, x, *_ in lines) != len(used):
        return "the places of the tree couldn't be read"
    there = {
        (x["source"], x["n"], x["words"])
        for e in steps()
        if e["door"] == "sentences"
        for x in csv.DictReader(
            io.StringIO(
                (P / "data" / f"{e['asked'].split(':')[0]}.csv").read_text(encoding="utf-8")
            )
        )
    }
    if odd := [
        f"{x[0]} {x[1]}" for k, x, *_ in lines if k == "place" and tuple(x[:3]) not in there
    ]:
        return (
            f"these sentences don't stand in any text that `sentences` saved: {', '.join(odd[:10])}"
        )
    global HANGS
    HANGS = (
        [x[0] for k, x, *_ in lines if k == "place"],
        [
            (by[q], x[0])
            for q, x in zip(
                used, [x for k, x, *_ in lines if k == "place" and x[4] in ("tested", "derived")]
            )
        ],
        list(
            dict.fromkeys(
                (x[0], low)
                for k, x, *more in lines
                if k == "place"
                for r in more[1]
                if (low := r.rsplit(" ", 1)[0]) != x[0]
            )
        ),
    )
    if team.on() and (no := team.tree(HANGS[1], HANGS[2])):
        return no
    md, page = tree.show(NAME, lines, [(by[q], who[by[q]]) for q in used])
    (P / "tree.md").write_text(md, encoding="utf-8", newline="\n")
    (P / "tree.html").write_text(page, encoding="utf-8", newline="\n")


def log_table(upto):
    """The first steps as the table that Lean checks."""
    o = io.StringIO()
    w = csv.writer(o, lineterminator="\n")
    w.writerow(["n", "who", "did", "what", "about", "before", "mark"])
    for e in steps()[: int(upto)]:
        w.writerow(guard.line_of(e))
    return o.getvalue()


def work_of(log):
    """What `KeptRules` says about a log, worked out here. Lean refuses it if it is wrong."""
    once = lambda l: list(dict.fromkeys(l))
    tries = lambda c, did: sum(s["did"] == did and s["what"] == c for s in log)
    late = once(
        s["about"]
        for i, s in enumerate(log)
        if s["did"] == "opens"
        and any(e["did"] == "values" and e["what"] == s["what"] for e in log[:i])
    )
    count = lambda name, did: sum(s["did"] == did and s["about"] == name for s in log)
    return (
        len(log),
        [
            (s, tries(s, "answer"), tries(s, "accepted"))
            for s in once(s["what"] for s in log if s["did"] == "certified")
        ],
        late,
        once(s["what"] for s in log if s["did"] == "certified" and s["who"] == "AI"),
        [
            (s, count(s, "program"), count(s, "real run"), count(s, "finished"))
            for s in once(s["about"] for s in log if s["did"] == "program")
        ],
        [s["what"] for s in log if s["did"] == "cannot"],
        log[-1]["mark"],
    )


def finish(challenge=""):
    """Prove how the work was done, once everything else is answered. Give the name of the certified challenge about the log, `HowIWorked` unless you wrote a stricter one. The software enters the log and hands it in; you can't."""
    challenge = challenge or rules_name()
    if challenge not in certified():
        return f"no person has certified {challenge} yet, or not in time. It has to be certified before any value is shown"
    if not about_work(challenge):
        return f"{challenge} isn't about the log. Use `answer`"
    if n := broken():
        return f"the log is broken at step {n}, so nothing can be proved about it"
    if any("who" not in s for s in steps()):
        return "this log was begun by an older version, which didn't write down when values were shown. So nothing can be proved about it"
    e = note("finish", challenge, b"")
    upto = e["n"]
    name = f"log{sum(s['door'] == 'finish' for s in steps())}"
    said = organum(
        "record",
        "--run",
        f"organum-mcp --closed . log {upto} trace/trace.jsonl",
        "--with",
        f"organum {version('organum')}, closed.py {sha(Path(__file__).read_bytes())[:16]}",
        "--name",
        name,
        "--about",
        "one step of the work, written down by the software",
        "--unseen",
        *[
            x
            for k in ("who", "did", "what", "about", "before", "mark")
            for x in ("--type", f"{k}=String")
        ],
    )
    if f"✓ {name} is a record" not in said:
        return "the log couldn't be entered: " + said[-1500:]
    count, questions, late, by_ai, made, stopped, last = work_of(
        list(csv.DictReader(io.StringIO(log_table(upto))))
    )
    q = lambda s: json.dumps(s, ensure_ascii=False)
    work = f"⟨{count}, [{', '.join(f'({q(c)}, {a}, {b})' for c, a, b in questions)}], [{', '.join(map(q, late))}], [{', '.join(map(q, by_ai))}], [{', '.join(f'({q(c)}, {a}, {b}, {d})' for c, a, b, d in made)}], [{', '.join(map(q, stopped))}], {q(last)}⟩"
    if challenge == team.CHALLENGE:
        began, there = (
            [s for s in steps()[:upto] if s["door"] == "begins"],
            list(dict.fromkeys(s["asked"] for s in steps()[:upto] if s["door"] == "in tree")),
        )
        if not there:
            return "no tree was accepted yet, and this is about the papers in it. Hand in the tree first"
        workers = {
            p: ", ".join(q(s["asked"]) for s in began if s["about"] == p)
            for p in dict.fromkeys(s["about"] for s in began)
        }
        work += f" [{', '.join(f'({q(p)}, [{w}])' for p, w in workers.items())}] [{', '.join(map(q, there))}]"
    log = f"({name}.value.map fun r => ⟨r.n, r.who, r.did, r.what, r.about, r.before, r.mark⟩)"
    text = f"import {NAME}.Data.{name[0].upper() + name[1:]}\nimport {home_of(challenge)}\n\n" + (
        in_parts(challenge, log, work)
        or f"theorem answer : {challenge} {log} {work} := by\n  unfold {challenge}; decide +kernel\n"
    )
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / f"Work{upto}.lean"
        f.write_text(text, encoding="utf-8")
        said = organum("answer", challenge, str(f), "--ai", "none: put together by organum-mcp")
    ok = "✓ accepted" in said
    note("accepted" if ok else "refused", challenge, said.encode())
    open_ = [c for c, a, b in questions if not b and c != challenge]
    return (
        (
            f"Lean accepts it: {challenge} holds for the log up to step {upto}.\n"
            if ok
            else f"Lean refuses it: the log up to step {upto} breaks a rule of {challenge}, or this check failed.\n{broke(challenge, name)}\n{said[-1500:]}\n"
        )
        + "".join(f"- {c}: {a} tries, {b} accepted\n" for c, a, b in questions)
        + (
            f"Certified after values of its own table were shown: {', '.join(late)}\n"
            if late
            else ""
        )
        + (
            f"Certified by {'checkers, AIs that did none of the work' if team.on() else 'the AI'}, because the person left them to it: {', '.join(by_ai)}\n"
            if by_ai
            else ""
        )
        + (
            "".join(
                f"- {p}: {sum(s['about'] == p for s in began)} worker(s) of its own\n"
                for p in there
            )
            if challenge == team.CHALLENGE
            else ""
        )
        + "".join(
            f"- program {c}: {a} versions, {b} real runs, {d} finished\n" for c, a, b, d in made
        )
        + "".join(f"- can't be done: {s}\n" for s in stopped)
        + (
            f"NOT FINISHED: no answer to {', '.join(open_)} was accepted. This shows only that the rules were kept so far. Tell the person so first.\n"
            if open_
            else ""
        )
        + "It rests on this software having written down every step. Someone with access to this computer could rewrite the whole log. What you do from now on isn't in it: use `finish` again."
    )


def in_parts(challenge, log, work):
    """The proof about a long log, each rule as a theorem of its own, so that Lean needs little memory at a time. None for a challenge of another form than the usual two: that is proved in one piece."""
    lean = "".join(
        (P / NAME / f"{m}.lean").read_text(encoding="utf-8")
        for m in ("Workflow", "Team")
        if (P / NAME / f"{m}.lean").exists()
    )
    body = lambda n: (
        re.sub(r"\s+", " ", m[1])
        if (
            m := re.search(
                rf"(?ms)^def {n} .*?: Prop :=(.*?)(?=^(?:def|theorem|instance|/--|/-!|end)|\Z)",
                lean,
            )
        )
        else ""
    )
    usual, mine = body("KeptRules"), body(challenge)
    tail = "papers ≠ [] ∧ papers = papersIn log ∧ team = teamIn log"
    if not mine.strip().startswith(f'KeptRules "{challenge}" log work') or re.sub(
        r'KeptRules "\w+" log work|Always \w+ log|∧|\s|' + re.escape(tail), "", mine
    ):
        return None
    rules = lambda t: [
        x.replace("(rulesComeFirst rules)", f'(rulesComeFirst "{challenge}")')
        for x in re.findall(r"Always (\w+|\(rulesComeFirst rules\)) log", t)
    ]
    parts, names = [], []

    def part(says, first=""):
        names.append(f"part{len(names) + 1}")
        parts.append(f"theorem {names[-1]} : {says} := by {first}decide +kernel\n")
        return names[-1]

    kept = [part(f"Always {r} theLog") for r in rules(usual)]
    w = "theWork"
    told = [
        part(f"{w}.steps = theLog.length"),
        part(
            f"{w}.questions = (certifiedIn theLog).map (fun c => (c, triesIn theLog c))",
            "simp only [tries_fast]; ",
        ),
        part(f"{w}.late = lateIn theLog", "rw [late_fast]; "),
        part(
            f'{w}.byAI = once ((theLog.filter fun s => s.did == "certified" && s.who == "AI").map (·.what))'
        ),
        part(f"{w}.programs = programsIn theLog", "rw [programs_fast]; "),
        part(f'{w}.cannot = (theLog.filter (·.did == "cannot")).map (·.what)'),
        part(f'{w}.lastMark = (theLog.getLast?.map (·.mark)).getD ""'),
    ]
    close = lambda l: f"⟨{', '.join(l)}⟩"
    own, rest = work[: work.rindex("⟩") + 1], work[work.rindex("⟩") + 1 :].strip()
    proof = close([*kept, f"work_parts {close(told)}"])
    if tail in mine:
        lists = re.match(r"(\[.*\]) (\[[^\]]*\])$", rest, re.S)
        proof = close(
            [
                proof,
                *[part(f"Always {r} theLog") for r in rules(mine)],
                part(f"{lists[2]} ≠ ([] : List String)"),
                part(f"{lists[2]} = papersIn theLog"),
                part(f"{lists[1]} = teamIn theLog"),
            ]
        )
    return (
        f"{fast()}\nabbrev theLog : List Step := {log}\nabbrev theWork : Work := {own}\n\n"
        + "".join(parts)
        + f"\ntheorem answer : {challenge} {log} {work} := by\n  unfold {challenge} KeptRules; exact {proof}\n"
    )


def fast():
    """What lets Lean check a long log, with the proofs that it means the same: for one AI, or also for a team."""
    t = (Path(__file__).parent / "Fast.lean").read_text(encoding="utf-8")
    one, rest = t.split("/-! And the rules for a team. -/")
    more, order = rest.split("/-! And the order of the papers. -/")
    return one + (
        more
        + (order if "def bottomUp" in (P / NAME / "Team.lean").read_text(encoding="utf-8") else "")
        if team.on()
        else ""
    )


def broke(challenge, name):
    """Which of the usual rules Lean refuses for this log, and at which steps."""
    given = {"rulesComeFirst": f'(rulesComeFirst "{challenge}")'}
    found = [
        r
        for m in ("Workflow", "Team")
        if (f := P / NAME / f"{m}.lean").exists()
        for r in re.findall(
            r"(?m)^def (\w+)(?: \(rules : String\))? : Rule\b", f.read_text(encoding="utf-8")
        )
    ]
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Which.lean"
        f.write_text(
            f"""import {NAME}.Data.{name[0].upper() + name[1:]}
import {NAME}.{"Team" if team.on() else "Workflow"}
open Organum.{NAME}
def theLog : List Step := {name}.value.map fun r => ⟨r.n, r.who, r.did, r.what, r.about, r.before, r.mark⟩
def refusedAt (r : Rule) : List Nat := (theLog.zipIdx.filter fun (s, i) => !r (theLog.take i) s).map (·.2 + 1)
"""
            + "".join(
                f'#eval IO.println s!"RULE {r} {{refusedAt {given.get(r, r)}}}"\n' for r in found
            ),
            encoding="utf-8",
        )
        try:
            ran(
                [
                    "lake",
                    "build",
                    f"{NAME}.Data.{name[0].upper() + name[1:]}",
                    f"{NAME}.{'Team' if team.on() else 'Workflow'}",
                ],
                timeout=600,
                cwd=P,
            )
            r = ran(["lake", "env", "lean", str(f)], timeout=600, cwd=P)
        except subprocess.TimeoutExpired:
            return "Which rule it is couldn't be found out in time."
    seen = re.findall(r"RULE (\w+) \[(.*?)\]", r.stdout)
    if len(seen) < len(found):
        return "Which rule it is couldn't be found out."
    return (
        "Broken: " + "; ".join(f"{x} at step {n}" for x, n in seen if n)
        if any(n for _, n in seen)
        else "None of the usual rules is broken, so the fault is in a rule of your own, in what the software says about the log, or in the check. Tell the person just that."
    )


def set_up():
    """The rules about the work, and what it means to formalize a whole text, in Lean, in a project that doesn't have them yet."""
    for m in ("Workflow", "Task"):
        f = P / NAME / f"{m}.lean"
        if f.parent.exists() and not f.exists():
            f.write_text(
                (Path(__file__).parent / f"{m}.lean")
                .read_text(encoding="utf-8")
                .replace("PROJECT", NAME),
                encoding="utf-8",
                newline="\n",
            )


def wrong(name, why, instead=""):
    """Mark a record as wrong. It stays, readers see why, and answers that rest on it no longer stand. First enter the right data as a record of its own, and give its name in `instead`, if there is any."""
    if not any((P / "data" / f"{name}{x}").exists() for x in TABLES):
        raise ValueError(f"there is no record {name} here")
    note("wrong", name, why.encode())
    return organum(
        "withdraw", name, "--wrong", why, *(["--replaced-by", instead] if instead else [])
    )[-3000:]


def notes(text):
    """Write notes.md, for the person who certifies: the statements, what each needs, and what is missing."""
    note("notes", "notes.md", text.encode())
    (P / "notes.md").write_text(text, encoding="utf-8", newline="\n")
    return "saved"


DOORS = {
    "search": (search, {"words": "string"}),
    "open": (open_, {"address": "string", "start": "integer"}),
    "read": (read, {"file": "string", "start": "integer"}),
    "record": (
        record,
        {
            "file": "string",
            "name": "string",
            "about": "string",
            "columns": "array",
            "as_names": "array",
            "from_row": "integer",
            "to_row": "integer",
            "id": "string",
        },
    ),
    "run": (run, {"program": "string", "name": "string", "inputs": "array", "about": "string"}),
    "quote": (quote, {"file": "string", "name": "string", "about": "string", "figures": "list"}),
    "draft": (draft, {"module": "string", "text": "string"}),
    "value": (value, {"name": "string"}),
    "answer": (answer, {"challenge": "string", "text": "string"}),
    "finish": (finish, {"challenge": "string"}),
    "program": (
        program,
        {
            "name": "string",
            "about": "string",
            "text": "string",
            "takes": "array",
            "gives": "string",
            "cases": "list",
        },
    ),
    "fetch": (fetch, {"addresses": "array", "file": "string", "column": "string"}),
    "sample": (sample, {"file": "string", "form": "boolean"}),
    "sentences": (
        sentences,
        {
            "file": "string",
            "name": "string",
            "source": "string",
            "first": "string",
            "last": "string",
        },
    ),
    "method": (
        method,
        {
            "name": "string",
            "sentence": "string",
            "granted": "string",
            "wanted": "array",
            "unwanted": "array",
        },
    ),
    "ready": (ready, {"questions": "array"}),
    "certify": (certify, {"name": "string", "asks": "string"}),
    "cannot": (cannot, {"why": "string", "tried": "string"}),
    "wrong": (wrong, {"name": "string", "why": "string", "instead": "string"}),
    "notes": (notes, {"text": "string"}),
}


def doors():
    return (
        {
            **DOORS,
            "paper": (
                team.paper,
                {"name": "string", "address": "string", "why": "string", "needed_by": "array"},
            ),
            "rests_on": (team.rests_on, {"paper": "string", "on": "string", "why": "string"}),
            "begin": (team.begin, {"paper": "string"}),
            "definitions": (team.definitions, {"words": "string"}),
            "hand_on": (team.hand_on, {"names": "array", "why": "string"}),
            "check": (team.check, {}),
            "object": (team.object_, {"name": "string", "why": "string"}),
        }
        if P and team.on()
        else DOORS
    )


LATE = 1740  # Claude Code gives a request up after 30 minutes. One that waited so long is heard by nobody any more


def asked():
    """The requests, in order. They are read while another is answered, so that one that was called off meanwhile is known. Gives each with the reason not to begin it, or None."""
    line, off = queue.Queue(), set()

    def listen():
        for l in sys.stdin:
            m = json.loads(l)
            if m.get("method") == "notifications/cancelled":
                off.add(json.dumps((m.get("params") or {}).get("requestId")))
            elif "id" in m:
                line.put((time.monotonic(), m))
        line.put(None)

    threading.Thread(target=listen, daemon=True).start()
    while got := line.get():
        since, m = got
        yield (
            m,
            "it was called off before its turn came"
            if json.dumps(m["id"]) in off
            else "it waited too long for its turn"
            if time.monotonic() - since > LATE
            else None,
        )


def serve():
    global CALL, WHO
    sys.stdin.reconfigure(encoding="utf-8")
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    for m, late in asked():
        q, r = m["method"], {}
        if q == "initialize":
            r = {
                "protocolVersion": m["params"]["protocolVersion"],
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "door", "version": "0.1"},
            }
        elif q == "tools/list":
            r = {
                "tools": [
                    {
                        "name": n,
                        "description": f.__doc__.strip(),
                        "inputSchema": {
                            "type": "object",
                            "properties": {
                                k: {
                                    "type": "array" if t == "list" else t,
                                    **(
                                        {"items": {"type": "object" if t == "list" else "string"}}
                                        if t in ("array", "list")
                                        else {}
                                    ),
                                }
                                for k, t in a.items()
                            },
                            "required": [
                                k
                                for k in a
                                if k not in ("start", "from_row", "to_row", "id", "first", "last")
                                and n not in ("run", "finish", "fetch")
                                and (n, k)
                                not in (
                                    ("sample", "form"),
                                    ("cannot", "tried"),
                                    ("wrong", "instead"),
                                    ("paper", "needed_by"),
                                    ("definitions", "words"),
                                    ("hand_on", "why"),
                                )
                            ],
                        },
                    }
                    for n, (f, a) in doors().items()
                ]
            }
        elif q == "tools/call":
            n, a = m["params"]["name"], m["params"].get("arguments") or {}
            CALL, WHO, no = call_of(n, a), LEAD, None
            try:
                takes = doors()[n][1] if n in doors() else {}
                if wrong := [k for k in a if k not in takes]:
                    raise ValueError(
                        f"{n} takes {', '.join(takes) or 'nothing'}, and not {', '.join(wrong)}"
                        if n in doors()
                        else f"there is no tool {n} here"
                    )
                if TOOLS == "mcp__door__" and n in doors():
                    from .cloud import passed

                    who = passed(n, (m["params"].get("_meta") or {}).get("claudecode/toolUseId"))
                    if who is None:
                        raise ValueError(
                            "the hook that refuses Claude's other tools isn't at work in this session, so nothing can be done here. Stop, and tell the person exactly this"
                        )
                    if team.on():
                        WHO = who or LEAD
                        no = team.refused(n, a)
                    if no:
                        raise ValueError(no)
                if late:
                    raise ValueError(f"nothing was done: {late}. Ask again if you still need it")
                said, bad = doors()[n][0](**a), False
            except guard.Down as e:
                said, bad = str(e), True
            except Exception as e:
                if (
                    TOOLS == "mcp__door__"
                    and team.on()
                    and WHO != LEAD
                    and not team.me()
                    and not team.checker()
                ):
                    WHO = "software"  # a worker that has no paper yet stands in the log as nobody
                said, bad = f"{type(e).__name__}: {e}", True
                try:
                    note("failed", n, repr(e).encode())
                except guard.Down as e:
                    said = str(e)
            if (
                TOOLS == "mcp__door__"
            ):  # in the cloud the person writes to the session instead (cloud.py)
                said = re.sub(
                    r"/organum-closed:leave ",
                    "leave ",
                    re.sub(
                        r"/organum:certify (\w+)",
                        r"yes \1 NUMBER (the number stands at the end of its page, which the software writes when you stop)",
                        said,
                    ),
                )
            if CALL:  # refused before anything was looked at
                try:
                    note("nothing", CALL, said.encode())
                except guard.Down as e:
                    said, bad = (
                        str(e),
                        True,
                    )  # not even that can be written down, so it isn't told either
            r = {"content": [{"type": "text", "text": said}], "isError": bad}
        print(json.dumps({"jsonrpc": "2.0", "id": m["id"], "result": r}), flush=True)


def broken():
    """The first step of the log that isn't as it was written, read from the file itself."""
    HELD.pop("log", None)
    before = "start"
    for i, e in enumerate(steps(), 1):
        mark = e["mark"]
        if (
            e["n"] != i
            or e["before"] != before
            or sha(json.dumps({k: v for k, v in e.items() if k != "mark"}, sort_keys=True).encode())
            != mark
        ):
            return i
        before = mark


def close():
    """Make the trace a table for `organum record`."""
    if n := broken():
        return f"the trace is broken at step {n}"
    certified()
    with (P / "data" / "trace.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["n", "door", "asked", "got", "before", "mark"])
        for e in steps():
            w.writerow(
                [
                    e["n"],
                    e["door"],
                    e["asked"].replace("\n", " "),
                    e["got"][:16],
                    e["before"][:16],
                    e["mark"][:16],
                ]
            )
    return f"{len(steps())} steps, last mark {steps()[-1]['mark'] if steps() else 'none'}"


# --- what the hook does ----------------------------------------------------------------------------------------------

CLOSED = "This project is closed: only Organum's own tools can be used here, so that everything looked at is written down"


def gate(tool):
    return (
        None
        if tool == VIEW
        or tool == "ToolSearch"
        or (tool.startswith(TOOLS) and tool[len(TOOLS) :] in doors())
        or (tool in ("Agent", "SubagentHandback") and P and team.on())
        else CLOSED
    )  # with a team: a worker starts, and hands back its report


def logs(transcript):
    """Compares the trace with the log that Claude Code itself keeps. Gives (whether they agree, or None if that isn't known, and what to say).
    The form of that log is Claude Code's own and can change, so whatever can't be read counts as not known."""
    first = next(iter(steps()), None)
    place, begun = (
        Path(transcript).parent,
        datetime.datetime.fromisoformat(first["at"].replace("Z", "+00:00")).timestamp()
        if first
        else 0,
    )
    if not first:
        return None, "nothing was used yet"
    files = sorted(
        f for f in place.rglob("*.jsonl") if f.stat().st_mtime >= begun - 1
    )  # other sessions in this folder and sub-agents too
    used, refused, typed, talked, since = {}, set(), 0, 0, "9"
    try:
        for f in files:
            for l in f.read_text(encoding="utf-8").splitlines():
                line = json.loads(l)
                since = min(since, line.get("timestamp") or "9")
                c = (line.get("message") or {}).get("content") or []
                if isinstance(c, str):
                    typed += "<bash-input>" in c
                    continue
                for b in c:
                    if b["type"] == "tool_result":
                        talked += 1
                        why = (
                            b["content"]
                            if isinstance(b.get("content"), str)
                            else json.dumps(b.get("content"), ensure_ascii=False)
                        )
                        if b.get("is_error") and (
                            CLOSED in why
                            or why.startswith("<tool_use_error>Error: No such tool available")
                        ):
                            refused.add(b["tool_use_id"])
                    if b["type"].endswith("tool_use"):
                        used[b["id"]] = b["name"], b["input"]
    except (ValueError, KeyError, TypeError, AttributeError, OSError) as e:
        return (
            None,
            f"Claude Code's own log has a form that can't be read here ({type(e).__name__})",
        )
    if since == "9":
        since = ""  # a log without times is compared with every step
    if not used or not talked:
        return (
            None,
            "no use of any tool was found in Claude Code's own log, so its form has probably changed",
        )
    done = [v for k, v in used.items() if k not in refused]
    other = sorted({n for n, _ in done if gate(n)})
    seen = Counter(call_of(n[len(TOOLS) :], a) for n, a in done if n.startswith(TOOLS))
    wrote = Counter(
        s["call"] for s in steps() if s.get("call") and s["at"] >= since[:19]
    )  # what an earlier session did, on another machine, isn't in this log
    said = []
    if other:
        said.append("Other tools were used: " + ", ".join(other) + ".")
    if typed:
        said.append(
            f"{typed} command(s) were typed into the session with an exclamation mark, and Claude saw what they gave."
        )
    if seen - wrote:
        said.append("In Claude Code's log but not in the trace: " + "; ".join(seen - wrote) + ".")
    if wrote - seen:
        said.append("In the trace but not in Claude Code's log: " + "; ".join(wrote - seen) + ".")
    if n := broken():
        said.append(f"The trace is broken at step {n}.")
    prints = {f.relative_to(place).as_posix(): sha(f.read_bytes()) for f in files}
    (P / "trace" / "claude-code-log.json").write_text(
        json.dumps(
            {
                "logs": prints,
                "doors": sum(seen.values()),
                "refused": len(refused),
                "other": other,
                "said": said,
            },
            indent=1,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return (
        not said,
        " ".join(said)
        or f"Claude Code's own log lists the same {sum(seen.values())} uses of the doors and no other tool",
    )


def hook(event):
    """The answer to one event of the plugin organum-closed."""
    kind = event.get("hook_event_name")
    if kind == "PreToolUse":
        why = gate(event.get("tool_name", ""))
        return {
            "hookSpecificOutput": {
                "hookEventName": kind,
                "permissionDecision": "deny" if why else "allow",
                "permissionDecisionReason": why or "one of Organum's own tools",
            }
        }
    from .claude_code import project

    if not (p := project(event["cwd"])):
        return (
            {
                "systemMessage": "organum-closed: this isn't an Organum project, and every tool is switched off here"
            }
            if kind == "SessionStart"
            else {}
        )
    at(p.root)
    if kind == "UserPromptExpansion":
        if event.get("command_name") != "organum-closed:leave":
            return {}
        try:
            said = leave(event.get("command_args", ""))
        except (guard.Down, guard.Refused) as e:
            said = f"✗ Nothing was left to the AI: {e}"
        return {
            "decision": "block",
            "reason": said,
            "hookSpecificOutput": {"hookEventName": kind, "suppressOriginalPrompt": True},
        }
    if kind == "SessionStart":
        mark = P / ".organum" / "closed"
        mark.parent.mkdir(exist_ok=True)
        mark.write_text(event["session_id"], encoding="utf-8")
        return {
            "systemMessage": f"{NAME} is closed: Claude can only use Organum's own tools, and each use is written down in trace/",
            "hookSpecificOutput": {
                "hookEventName": kind,
                "additionalContext": f"{NAME} is a closed Organum project. Your only tools are those of the server door.",
            },
        }
    if kind == "Stop":
        same, said = logs(event["transcript_path"])
        if same is not True and steps():
            return {"systemMessage": f"organum-closed: {said}"}
    return {}


def main(folder, what="serve", *more):
    from .project import Project, find_lean

    find_lean()
    at(Project(Path(folder)).root)
    if what == "serve":
        set_up()
        serve()
    elif what == "team":
        set_up()
        (P / NAME / "Team.lean").write_text(
            (Path(__file__).parent / "Team.lean")
            .read_text(encoding="utf-8")
            .replace("PROJECT", NAME),
            encoding="utf-8",
            newline="\n",
        )
    elif what == "close":
        print(close())
    elif what == "shut":
        shut.main(P, *more)
    elif what == "log":
        print(log_table(more[0]), end="")
    else:
        sys.exit("organum-mcp --closed FOLDER [close | log N | team]")
