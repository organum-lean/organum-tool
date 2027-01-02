"""Data files as Organum records. One path for every kind of observation: a table (CSV, TSV, JSON or
JSON lines), one row per observation, and a line in organum.toml saying where it came from. The Lean
file is written from the table and never edited by hand, so `organum check` can write it again and compare."""

import csv
import datetime
import hashlib
import io
import json
import re
import tempfile
import urllib.parse
from decimal import Decimal, InvalidOperation
from pathlib import Path

from .plugins import output
from .project import Problem, run, write

ORIGINS = ("program", "instrument", "person", "paper", "other")
KEYWORDS = set(
    """abbrev at axiom by class def deriving do else end example extends for from fun have if import in
inductive instance let macro match mut mutual namespace notation of open prefix private protected return section show
structure syntax then theorem universe variable where while with Type Prop Sort true false""".split()
)
FORMATS = (".csv", ".tsv", ".json", ".jsonl")
RUN = (
    "command",
    "language",
    "version",
    "code",
    "inputs",
    "output",
    "who",
    "day",
)  # the details of a program's run, as Organum/Standard.lean wants them
TRIED = 15_000  # from this length on, Lean tries a table before it is entered. The shortest we saw it refuse had about 24,000
MAX_BYTES = 90_000  # Organum takes files under 100 KB


def reader(p, path):
    """The plugin that reads this kind of file, if the project names one."""
    own = [k for k in p.readers if "." + k in FORMATS]
    if own:
        raise Problem(
            f"organum.toml: the tool reads .{own[0]} itself; [read] is for other kinds of file"
        )
    return p.readers.get(path.suffix.lower().lstrip("."))


TO_TABLE = 'organum record data/NAME.csv --originals THE_FILE --made-by "python flat.py"'
TO_FLAT = f"A small program of yours can make the table: it gets the file's path as input and prints CSV. Then: {TO_TABLE}"


def no_table(kind):
    return (
        f'{kind or "this kind of file"} is not a table. Use .csv, .tsv, .json or .jsonl. For a paper or a picture, your AI can read it: --ask "what to look for" (`organum set ai` connects one). '
        f"A program of yours can too: {TO_TABLE}. For every such file, name it under [read] in organum.toml"
    )


def table(p, path):
    """The table's columns and its rows, each cell as text (None if empty)."""
    kind, plugin = path.suffix.lower(), reader(p, path)
    try:
        if plugin:
            kind, text = ".csv", output(p, plugin, str(path))
        else:
            text = path.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError:
        if kind in (".csv", ".tsv", ".json", ".jsonl", ".txt"):
            raise Problem(f"{path.name}: not saved as UTF-8 (in Excel: Save as, CSV UTF-8)")
        raise Problem(f"{path.name}: {no_table(kind)}")
    if kind in (".csv", ".tsv"):
        rows = [
            r
            for r in csv.reader(
                io.StringIO(text, newline=""), delimiter="\t" if kind == ".tsv" else ","
            )
            if any(c.strip() for c in r)
        ]
        if not rows:
            raise Problem(f"{path.name}: empty")
        columns, rows = [c.strip() for c in rows[0]], rows[1:]
        for i, r in enumerate(rows, 2):
            if len(r) != len(columns):
                raise Problem(
                    f"{path.name}: row {i} has {len(r)} cells, the header has {len(columns)}"
                )
        return columns, [[c.strip() or None for c in r] for r in rows]
    if kind in (".json", ".jsonl"):
        try:
            load = lambda s: json.loads(
                s, parse_float=str, parse_int=str
            )  # keep numbers as they were written
            items = (
                load(text) if kind == ".json" else [load(l) for l in text.splitlines() if l.strip()]
            )
        except json.JSONDecodeError as e:
            raise Problem(f"{path.name}: {e}")
        if not isinstance(items, list) or not items or not all(isinstance(x, dict) for x in items):
            raise Problem(
                f'{path.name}: this JSON is not one list with an object per row, such as [{{"pond": "north", "frogs": 4}}]. {TO_FLAT}'
            )
        columns = list(dict.fromkeys(k for x in items for k in x))
        if any(isinstance(v, (dict, list)) for x in items for v in x.values()):
            raise Problem(
                f"{path.name}: a row holds a list or an object inside it, and a table has one value per cell. {TO_FLAT}"
            )
        cell = lambda v: (
            None if v is None else ("true" if v else "false") if isinstance(v, bool) else str(v)
        )
        return columns, [[cell(x.get(c)) for c in columns] for x in items]
    raise Problem(f"{path.name}: {no_table(kind)}")


def number(s):
    """The decimal a cell writes, exactly; None if it is not a number."""
    if not re.fullmatch(r"[-+]?(\d+\.?\d*|\.\d+)([eE][-+]?\d+)?", s) or re.match(r"[-+]?0\d", s):
        return None  # 007 is a name, not seven
    try:
        return Decimal(s)
    except InvalidOperation:
        return None


def column_type(cells):
    seen = [c for c in cells if c is not None]
    if seen and all(c.lower() in ("true", "false") for c in seen):
        return "Bool"
    if seen and all(re.fullmatch(r"0|[1-9]\d*", c) for c in seen):
        return "Nat"
    if seen and all(re.fullmatch(r"-?(0|[1-9]\d*)", c) for c in seen):
        return "Int"
    if seen and all(number(c) is not None for c in seen):
        return "Rat"
    return "String"


def literal(c, t, where):
    if c is None:
        return "none"
    if t == "String":
        return (
            '"'
            + c.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t")
            + '"'
        )
    if t == "Bool" and c.lower() in ("true", "false"):
        return c.lower()
    d = number(c) if t in ("Nat", "Int", "Rat") else None
    if d is None or (t != "Rat" and d != d.to_integral_value()) or (t == "Nat" and d < 0):
        raise Problem(f"{where}: {c!r} is not a {t}")
    s = format(d if t == "Rat" else d.to_integral_value(), "f")
    return f"({s})" if s.startswith("-") else s


def field(column, taken):
    f = re.sub(r"\W+", "_", column, flags=re.ASCII).strip("_") or "column"
    f = f[0].lower() + f[1:]
    if f[0].isdigit() or f in KEYWORDS:
        f = "c_" + f
    while f in taken:
        f += "_"
    taken.append(f)
    return f


def balanced(parts):
    """The parts appended two by two, so that Lean never nests deeply."""
    if len(parts) == 1:
        return parts[0]
    h = len(parts) // 2
    return f"({balanced(parts[:h])} ++\n   {balanced(parts[h:])})"


def capital(s):
    return s[0].upper() + s[1:]


def comment(s):
    return re.sub(r"\s+", " ", s).replace("-/", "- /").replace("/-", "/ -")


def lean_file(p, r):
    return p.root / p.lean[0] / "Data" / f"{capital(r['name'])}.lean"


def check_entry(r):
    for k in ("name", "file", "about", "from"):
        if not r.get(k):
            raise Problem(f"organum.toml: a [[records]] entry has no `{k}`")
    if not re.fullmatch(r"[a-z]\w*", r["name"], re.ASCII) or r["name"] in KEYWORDS:
        raise Problem(
            f"organum.toml: record name {r['name']!r} must be a word starting with a small letter"
        )
    if r["from"] not in ORIGINS:
        raise Problem(
            f"organum.toml: {r['name']}: `from` is one of {', '.join(ORIGINS)}, got {r['from']!r}"
        )


def originals(p, r):
    """The files a table was made from, as the project keeps them."""
    named = r.get("originals", [])
    out = {f for g in ([named] if isinstance(named, str) else named) for f in found(p, r, g)}
    return sorted(out, key=lambda f: f.relative_to(p.root).as_posix())


def found(p, r, pattern):
    try:
        fs = [f for f in p.root.glob(pattern) if f.is_file()]
    except (NotImplementedError, ValueError):
        raise Problem(
            f'{r["name"]}: `originals` are paths inside the project, such as "data/originals/*.json"'
        )
    if not fs:
        raise Problem(f"{r['name']}: no original file {pattern}")
    return fs


def made(p, r):
    """The table as the record's program makes it from the originals; None if no program is named."""
    if not r.get("made_by"):
        return None
    if not r.get("originals"):
        raise Problem(
            f'{r["name"]}: say which files `{r["made_by"]}` reads: originals = "data/originals/*.json"'
        )
    text = output(
        p,
        r["made_by"],
        input="".join(f.relative_to(p.root).as_posix() + "\n" for f in originals(p, r)),
    )
    return "\n".join(l for l in text.splitlines() if l.strip()) + "\n"


def same_table(p, r):
    """Whether the table is still what the originals give."""
    text, f = made(p, r), p.root / r["file"]
    return text is None or (f.is_file() and f.read_text(encoding="utf-8") == text)


UNKNOWN = "unknown"  # what stands where a detail isn't known, as Organum/PlatformVerdict.lean says


def run_details(r):
    """The details of the run that made a record, as other programs read them."""
    files = lambda l: [
        {"file": f, "fingerprint": h if h == UNKNOWN else f"sha256:{h}"} for f, h in l
    ]
    return {
        **{k: r["run"][k] for k in RUN},
        "code": files(r["run"]["code"]),
        "inputs": files(r["run"]["inputs"]),
        "output": f"sha256:{r['run']['output']}",
    }


def run_route(d):
    """The same details in the record itself, so that its fingerprint covers them."""
    files = lambda l: ", ".join(f"{f['file']} {f['fingerprint']}" for f in l)
    return comment(
        f"run: {d['command']}; {d['language']} {d['version']}; code {files(d['code'])}; "
        + (f"read {files(d['inputs'])}; " if d["inputs"] else "")
        + f"gave {d['output']}; run by {d['who']} on {d['day']}"
    )


def run_trouble(p, r):
    """Why a record isn't what its run gave, if it isn't."""
    from .platform import shared

    try:
        d = run_details(r)
    except (KeyError, TypeError, ValueError):
        return "the details of its run in organum.toml are not as the tool wrote them"
    if hashlib.sha256((p.root / r["file"]).read_bytes()).hexdigest() != r["run"]["output"]:
        return f"{r['file']} is not what the run gave. Put it back, or take the record out and run the program again"
    return shared(run=d)["unrun"]


def run_again(p, r):
    """Whether the program gives the same now, in words."""
    if r["run"]["command"] == UNKNOWN:
        raise Problem(f"nobody knows which command gave {r['name']}, so it can't be run again")
    text, changed = (
        output(p, r["run"]["command"]),
        [
            f
            for f, h in [*r["run"]["code"], *r["run"]["inputs"]]
            if not (p.root / f).is_file()
            or hashlib.sha256((p.root / f).read_bytes()).hexdigest() != h
        ],
    )
    same = hashlib.sha256(text.encode()).hexdigest() == r["run"]["output"]
    note = f" But {', '.join(changed)} changed since the recorded run" if changed else ""
    return same, (
        f"✓ {r['name']}: the program gave the same again."
        if same
        else f"! {r['name']}: the program gives something else now. The record still says what it gave on {r['run']['day']}."
    ) + note


def original_hash(p, r):
    """One fingerprint of the files a record was made from, or of its own file if that is the original."""
    fs = originals(p, r) or [p.root / r["file"]]
    if len(fs) == 1:
        return hashlib.sha256(fs[0].read_bytes()).hexdigest()
    return hashlib.sha256(
        "".join(hashlib.sha256(f.read_bytes()).hexdigest() for f in fs).encode()
    ).hexdigest()


def looked_hash(p, r):
    """A fingerprint of what somebody looked at: the table, and the types chosen for its columns."""
    return hashlib.sha256(
        (p.root / r["file"]).read_bytes() + json.dumps(r.get("types", {}), sort_keys=True).encode()
    ).hexdigest()[:16]


def came_in(p, r):
    """What the record says about how it came in, and why it may not be entered, if it may not. Lean decides both."""
    from .platform import draft

    if not {"looked_by", "unseen", "fetched_from", "read_by"} & set(r):
        return "", None  # entered before the tool asked
    looked = (
        "nobody"
        if r.get("unseen")
        else {"person": {"name": r["looked_by"]}}
        if r.get("looked_by") and r.get("looked_at") == looked_hash(p, r)
        else None
    )
    return draft(
        json.dumps(
            {
                "source": r["from"],
                "fetched": [comment(r["fetched_from"]), r.get("fetched_on", "an unknown day")]
                if r.get("fetched_from")
                else None,
                "reader": comment(r["read_by"]) if r.get("read_by") else None,
                "original": r.get("original_sha256") == original_hash(p, r),
                "looked": looked,
            },
            ensure_ascii=False,
        )
    )


def origin(p, r):
    """Where a record came from, in words."""
    told = came_in(p, r)[0] if (p.root / r["file"]).is_file() else ""
    if r.get("run"):
        return run_route(run_details(r)) + (f". {comment(r['detail'])}" if r.get("detail") else "")
    said = r["from"] + (f": {comment(r['detail'])}" if r.get("detail") else "")
    lacks = "; ".join(
        comment(x) for x in r.get("unknown", []) if told or not x.startswith("which ")
    )
    lacks = f". Not known: {lacks}" if lacks else ""
    if not told:
        return (said if r.get("detail") else f"{said}: not said which").rstrip(
            "." if lacks else ""
        ) + lacks
    return said.rstrip(".") + ("." if r.get("detail") else ":") + told.rstrip(".") + lacks


def came(p, r):
    """The sentence above a record on where it came from."""
    if not r.get("run"):
        return "Came from a " + comment(origin(p, r))
    d, more = r["run"], came_in(p, r)[0].rstrip(".")
    if lacks := r.get("unknown"):
        more = more + "." * bool(more) + " Not known: " + comment("; ".join(lacks))
    with_ = (
        f"{d['language']} {d['version']}"
        if UNKNOWN not in (d["language"], d["version"])
        else "with something unknown"
        if d["language"] == UNKNOWN
        else f"{d['language']}, version unknown"
    )
    return (
        comment(
            ("What a program gave" if d["command"] == UNKNOWN else f"What `{d['command']}` gave")
            + f" ({with_}), run by {d['who']} on {d['day'] if d['day'] != UNKNOWN else 'an unknown day'}. Lean didn't check what the program did"
            + (f". {r['detail'].rstrip('.')}" if r.get("detail") else "")
            + "." * bool(more)
        )
        + more
    )


def kept_from(p, r):
    """One sentence on the originals, with one fingerprint for all of them."""
    fs = originals(p, r)
    if not fs:
        return ""
    all_ = "".join(
        f"{f.relative_to(p.root).as_posix()} {hashlib.sha256(f.read_bytes()).hexdigest()}\n"
        for f in fs
    )
    by = f" by `{comment(r['made_by'])}`" if r.get("made_by") else ""
    return f" Made{by} from {len(fs)} original file{'s' * (len(fs) > 1)}, sha256:{hashlib.sha256(all_.encode()).hexdigest()}."


def made_of(p, r):
    """What a record was made from: the import of each, the lines that name them in front of its value, and a sentence. Lean then has them among what the
    record uses, so a mark on one of them reaches whatever rests on this record."""
    made = r.get("made_from", {})
    if not isinstance(made, dict) or not all(
        isinstance(v, list)
        and len(v) == 2
        and re.fullmatch(r"[\w.]+", n)
        and re.fullmatch(r"[\w.]+", v[0])
        for n, v in made.items()
    ):
        raise Problem(f"{r['name']}: `made_from` in organum.toml is not as the tool wrote it")
    if not made:
        return "", "", ""
    return (
        "".join(f"import {m}\n" for m in sorted({m for m, _ in made.values()})),
        "".join(f"  let _madeFrom := @{n}\n" for n in made),
        f" Made from what is here already: {', '.join(n.rsplit('.', 1)[-1] for n in made)}.",
    )


def outdated(p, r, ids):
    """What this record was made from and was corrected since then."""
    return [
        n.rsplit(".", 1)[-1]
        for n, (_, i) in r.get("made_from", {}).items()
        if i and n in ids and ids[n] != i
    ]


def shaped(p, r, fields):
    """For a record whose rows have a type written before the data: the import, and a function that fills it by column name."""
    shape = r["shape"]
    homes = [
        m
        for m, f in p.modules().items()
        if re.search(
            rf"(?m)^\s*structure\s+{re.escape(shape.rsplit('.', 1)[-1])}\b",
            f.read_text(encoding="utf-8"),
        )
    ]
    if len(homes) != 1:
        raise Problem(
            f"{r['name']}: the shape {shape} must be a `structure` in one Lean file of the project; found in {', '.join(homes) or 'none'}"
        )
    args = " ".join(f"({f} : {f'Option {t}' if opt else t})" for f, t, opt, _ in fields)
    return (
        f"import {homes[0]}\n",
        f"""/-- one row of `{r["name"]}`, each column put in the field of its name. -/
def rowOf{capital(r["name"])} {args} : {shape} :=
  {{ {", ".join(f"{f} := {f}" for f, *_ in fields)} }}""",
    )


def before(p, r):
    """The type each field of a record had when it was last written, and whether a cell could be empty. Other Lean may depend on them."""
    f = lean_file(p, r)
    text = f.read_text(encoding="utf-8") if f.is_file() else ""
    head = text[: text.find(f"\ndef {r['name']} : ")]  # what stands above the data
    return {
        m[1]: (m[3], bool(m[2]))
        for m in re.finditer(
            r"(?m)(?:^  |\()([^\s:(]+)\s*: (Option )?(Nat|Int|Rat|Bool|String)(?=\)|$)", head
        )
    }


def fields(columns, rows, given, old={}):
    """For each column its Lean name, its type, whether a cell is empty, and its own name. A correction that would only make a type
    narrower (`old` has the ones before it) leaves it as it was, so that what was said about the record keeps its meaning."""
    if set(given) - set(columns):
        raise Problem(f"no such column: {', '.join(sorted(set(given) - set(columns)))}")
    taken = []

    def typed(j, c):
        f, now, empty = (
            field(c, taken),
            column_type([x[j] for x in rows]),
            any(x[j] is None for x in rows),
        )
        t, option = old.get(f, (now, False))
        return (
            f,
            given.get(c)
            or (t if (now, t) in (("Nat", "Int"), ("Nat", "Rat"), ("Int", "Rat")) else now),
            empty or option,
            c,
        )

    return [typed(j, c) for j, c in enumerate(columns)]


def lean_text(p, r, day, draft=False, old=None):
    """The Lean file of one record. `old` are the types it had, if not those of the file that is there now. A draft is written the same way before it may be entered, to see whether it can be."""
    from . import checkup  # which is above this file

    check_entry(r)
    path = p.root / r["file"]
    if not path.is_file():
        raise Problem(f"{r['name']}: no file {r['file']}")
    columns, rows = table(p, path)
    given = r.get("types", {})
    if set(given) - set(columns):
        raise Problem(
            f"{r['name']}: `types` names no such column: {', '.join(sorted(set(given) - set(columns)))}"
        )
    if r.get("original_sha256") and r["original_sha256"] != original_hash(p, r):
        raise Problem(
            f"{r['name']}: {(r.get('originals') or [r['file']])[0]} is no longer the file it was entered from. Put it back as it was, or enter the new one under another name"
        )
    if r.get("run") and (why := run_trouble(p, r)):
        raise Problem(f"{r['name']}: {why}")
    if not draft and (why := came_in(p, r)[1]):
        raise Problem(f"{r['name']}: {why}")
    if not draft and (why := checkup.trouble(r)):
        raise Problem(why)
    fields_ = fields(columns, rows, given, before(p, r) if old is None else old)
    row = capital(r["name"]) + "Row"
    shape = r.get("shape")
    start, between, end = (f"rowOf{capital(r['name'])} ", " ", "") if shape else ("⟨", ", ", "⟩")
    arg = lambda x: f"({x})" if shape and " " in x and x[0] not in '("' else x
    values = [
        start
        + between.join(
            arg(f"some {literal(c, t, w)}" if opt and c is not None else literal(c, t, w))
            for c, (_, t, opt, col) in zip(x, fields_)
            for w in [f"{r['file']}, row {i}, {col}"]
        )
        + end
        for i, x in enumerate(rows, 2 if path.suffix.lower() in (".csv", ".tsv") else 1)
    ]
    chunks = [values[i : i + 100] for i in range(0, len(values), 100)] or [[]]
    value = balanced(["[" + ",\n    ".join(c) + "]" for c in chunks])
    width = max(len(f[0]) for f in fields_)
    lines = "\n".join(f"  {f:<{width}} : {f'Option {t}' if opt else t}" for f, t, opt, _ in fields_)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    route = run_route(run_details(r)) if r.get("run") else origin(p, r)
    fetched = (
        "fetch:" + urllib.parse.urlsplit(r["fetched_from"]).hostname.lower()
        if r.get("fetched_from")
        else None
    )
    plugin = reader(p, path)
    by = f" Read by the plugin `{comment(plugin)}`." if plugin else ""
    extra, rows_as = (
        shaped(p, r, fields_)
        if shape
        else (
            "",
            f"""/-- one row of `{r["name"]}`: {", ".join(comment(c) for c in columns)}. -/
structure {row} where
{lines}
  deriving Repr, DecidableEq""",
        )
    )
    imports, lets, made_ = made_of(p, r)
    text = f"""import Organum.Core
{imports}{extra}
/-!
# {comment(r["about"])}

Written by `organum record` from `{r["file"]}`; edit that file, not this one.
-/

namespace Organum.{p.name}

{rows_as}

{"set_option maxRecDepth 1000000 in" + chr(10) + "set_option maxHeartbeats 0 in" + chr(10) if the_log(r) and len(rows) > 800 else ""}/-- {comment(r["about"])} ({len(rows)} rows). {came(p, r)}.{by}{made_}{kept_from(p, r)}{checkup.told(r)} -/
def {r["name"]} : Record (List {shape or row}) :=
{lets}  {{ value :=
   {value},
    intake := {{ source := "sha256:{digest}", entered := "{day}",
                route := {literal(fetched or route, "String", "")}, submitter := "{r.get("submitter") or p.submitter}" }} }}

end Organum.{p.name}
"""
    if len(text.encode()) > MAX_BYTES and not the_log(r):
        raise Problem(
            f"{r['name']}: {len(text.encode()) // 1000} KB as Lean, and Organum takes files under 100 KB. "
            "Split the table into several files, one [[records]] entry each."
        )
    return text


def the_log(r):
    """Whether this is the log of a closed project, which can't be split: one proof is about all of it."""
    return (r.get("run") or {}).get("command", "").startswith("organum-mcp --closed . log ")


def buildable(p, r, text):
    """Refuse a table that is too long for Lean in one piece. How long that is depends on what the cells hold, so a long one is tried."""
    if len(text.encode()) < TRIED:
        return
    run(
        ["lake", "build", *re.findall(r"(?m)^import (\S+)", text)], p.root
    )  # in a new project nothing is built yet
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        write(Path(d) / "Table.lean", text)
        out = run(["lake", "env", "lean", str(Path(d) / "Table.lean")], p.root)
    if out.returncode:
        n, said = len(table(p, p.root / r["file"])[1]), (out.stdout + out.stderr).strip()
        if "maximum recursion depth" not in said:
            raise Problem(f"{r['name']}: Lean can't build it:\n{said[:600]}")
        raise Problem(
            f"{r['name']}: Lean can't take {n} rows like these in one piece. Split the table into files of at most {n // 2} rows, and enter each as a record of its own"
        )


def entry(r):
    """A record's entry in organum.toml."""

    def value(v):
        return (
            "{ "
            + ", ".join(
                f"{json.dumps(k, ensure_ascii=False)} = {json.dumps(x)}" for k, x in v.items()
            )
            + " }"
            if isinstance(v, dict)
            else json.dumps(v, ensure_ascii=False)
        )

    return "[[records]]\n" + "".join(f"{k} = {value(v)}\n" for k, v in r.items())


def parted(p, name):
    """organum.toml in parts, and which part is this record's entry."""
    parts = re.split(r"(?m)^(?=\[)", (p.root / "organum.toml").read_text(encoding="utf-8"))
    mine = [
        i
        for i, x in enumerate(parts)
        if x.startswith("[[records]]")
        and re.search(rf"""(?m)^name\s*=\s*["']{re.escape(name)}["']""", x)
    ]
    if len(mine) != 1:
        raise Problem(f"could not find the entry of {name} in organum.toml; change it by hand")
    return parts, mine[0]


def note_look(p, r):
    """Keep in organum.toml who looked at a record that changed, the types it now has, and what the check found."""
    from .checkup import KEPT  # which is above this file

    parts, i = parted(p, r["name"])
    keys = ("looked_by", "looked_at", "unseen", "types", *KEPT)
    rest = re.sub(rf"(?m)^({'|'.join(keys)})\s*=.*\n?", "", parts[i])
    parts[i] = (
        rest.rstrip()
        + "\n"
        + entry({k: r[k] for k in keys if r.get(k)}).split("\n", 1)[1]
        + rest[len(rest.rstrip()) + 1 :]
    )
    write(p.root / "organum.toml", "".join(parts))


def remove(p, name):
    """Take a record out of the project: its entry in organum.toml and its Lean file, not the data file."""
    r = next((r for r in p.records if r.get("name") == name), None)
    if not r:
        raise Problem(f"no record {name} in organum.toml")
    f = lean_file(p, r)
    mod = f"{p.lean[0]}.Data.{capital(name)}"
    users = [
        u.relative_to(p.root).as_posix()
        for u in p.modules().values()
        if re.search(rf"(?m)^import {re.escape(mod)}\s*$", u.read_text(encoding="utf-8"))
    ]
    if users:
        raise Problem(
            f"{name} is still used in {', '.join(users)}. Take out `import {mod}` and what needs it first."
        )
    parts, i = parted(p, name)
    write(p.root / "organum.toml", "".join(parts[:i] + parts[i + 1 :]).rstrip() + "\n")
    if f.is_file():
        f.unlink()
    return r["file"]


def day_of(path):
    """The day a written record carries, so that writing it again changes nothing else."""
    m = (
        re.search(r'entered := "([\d-]+)"', path.read_text(encoding="utf-8"))
        if path.is_file()
        else None
    )
    return m[1] if m else None


def refresh(p, look=None, only=None):
    """Write every record whose data or description changed. Returns what was written. If somebody looked at a record
    before it was entered, somebody has to look at what it is now: `look` shows it to them and notes who did. `only` names the one record to write, so that
    trouble with another doesn't stop it."""
    from . import checkup  # which is above this file

    done = []
    for r in p.records:
        if only and r.get("name") != only:
            continue
        check_entry(r)
        f, old = lean_file(p, r), None
        if not same_table(p, r):
            write(p.root / r["file"], made(p, r))
            done.append(r["file"])
        if r.get("looked_by") and r.get("looked_at") != looked_hash(p, r):
            lean_text(p, r, "2000-01-01", draft=True)
            checkup.do(p, r)
            if not look:
                raise Problem(f"{r['name']}: nobody has looked at it since it changed")
            look(r)
            note_look(p, r)
        if f.is_file():
            old = f.read_text(encoding="utf-8")
        if old is None or lean_text(p, r, day_of(f)) != old:
            if checkup.untrue(p, r) or not r.get(
                "checkup"
            ):  # it changed, or was put in organum.toml by hand
                if why := checkup.trouble(checkup.do(p, r)):
                    raise Problem(why)
                note_look(p, r)
            text = lean_text(p, r, datetime.date.today().isoformat())
            if old is not None:
                buildable(p, r, text)  # a new one was tried when it came in
            write(f, text)
            done.append(f.relative_to(p.root).as_posix())
    return done


def stale(p):
    """Records whose Lean file is not what the data file gives now."""
    from . import checkup  # which is above this file

    bad = []
    for r in p.records:
        check_entry(r)
        f = lean_file(p, r)
        if not f.is_file():
            bad.append(f"{r['name']}: not recorded yet")
        elif not same_table(p, r):
            bad.append(
                f"{r['name']}: {r['file']} is not what `{r['made_by']}` makes from the original files"
            )
        elif (
            r.get("looked_by")
            and r.get("looked_at") != looked_hash(p, r)
            or lean_text(p, r, day_of(f)) != f.read_text(encoding="utf-8")
        ):
            bad.append(
                f"{r['name']}: {r['file']}, its original files or its description changed since it was recorded, or the Lean file was edited"
            )
        elif checkup.untrue(p, r):
            bad.append(f"{r['name']}: organum.toml doesn't say what the check of its data finds")
    return bad


# ---------------------------------------------------------------- what people said about records, kept in the project for its readers


def note(p, folder, record, what):
    """Keep one note about one version of a record."""
    f = p.root / folder / f"{record.replace('@', '-')}.json"
    write(f, json.dumps(what, indent=1, ensure_ascii=False) + "\n")
    return f


def notes(p, folder):
    """The notes in a folder, by the version of the record each is about."""
    out = {}
    for f in sorted((p.root / folder).glob("*.json")):
        try:
            n = json.loads(f.read_text(encoding="utf-8"))
            out[n["record"]] = n
        except (json.JSONDecodeError, KeyError, TypeError):
            raise Problem(f"{folder}/{f.name} is not one the tool wrote")
    return out


def compared_by(n):
    return f"{n['rows']} rows compared with {n['source']}, {'by an AI, not a person: ' if n['ai'] else 'by '}{n['by']}, {n['when'][:10]}{', who is its source' if n.get('as_source') else ''}".replace(
        "all rows", "every row", 1
    )


def retracted_as(n):
    return f"{n['record']}: {n['reason']} ({n['by']}, {n['when'][:10]})"
