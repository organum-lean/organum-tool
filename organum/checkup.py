"""The check that every record goes through when it is made: its form, and how it fits the files it was made from. What it finds must be
corrected, or somebody says why it is right as it is, and the record then says so. The record also says what nobody could check here.

It runs on its maker's computer, so it finds mistakes and is no protection from a maker who wants to deceive."""

import collections
import csv
import hashlib
import html
import io
import json
import re

from . import records as rec
from .project import Problem

# A finding names rows and columns, never a value: somebody who may not see the data can read it

FORM = 1  # of these checks. A record keeps what the form of its day found, so that a later one doesn't change it
TABLES = (".csv", ".tsv", ".json", ".jsonl")
HOW = (
    "Correct the file and run `organum record {0}` again. Or, if it is right as it is, say why, and the record will show it to its readers: "
    'organum record {0} --despite "WHY"'
)
UNKNOWN = ("na", "n/a", "nan", "null", "none", "-", "–", "—", "?", ".", "unknown", "missing")
WORDS = (".txt", ".html", ".htm", ".md", ".xml", ".csv", ".tsv", ".json", ".jsonl")
KEPT = ("id", "checked", "unchecked", "found", "despite", "checkup")
FIGURE = re.compile(r"(?<![\w.])[-+]?\d[\d,]*\.?\d*(?:[eE][-+]?\d+)?|(?<![\w.])[-+]?\.\d+")


def some(rows, most=4):
    return ", ".join(str(i) for i in rows[:most]) + (
        f" and {len(rows) - most} more" if len(rows) > most else ""
    )


def many(n, one, more=None):
    return f"{n} {one if n == 1 else more or one + 's'}"


def lines_of(rows):
    return ("row " if len(rows) == 1 else "rows ") + some(rows)


def cells(path):
    """The rows of a CSV or TSV file as they stand there, each with its number."""
    try:
        text = path.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError:
        return None
    return [
        (i, r)
        for i, r in enumerate(
            csv.reader(
                io.StringIO(text, newline=""),
                delimiter="\t" if path.suffix.lower() == ".tsv" else ",",
            ),
            1,
        )
        if any(c.strip() for c in r)
    ]


def uneven(path):
    """The rows of a file that are longer or shorter than its header, in words, or None."""
    rows = cells(path) if path.suffix.lower() in (".csv", ".tsv") else None
    bad = [i for i, r in rows or [] if len(r) != len(rows[0][1])]
    return (
        f"{path.name}: {many(len(bad), 'row')} of {len(rows) - 1} {'has' if len(bad) == 1 else 'have'} more or fewer cells than the header ({lines_of(bad)})"
        if bad
        else None
    )


def length(p, path):
    """How many rows a file holds, if it is a table."""
    if path.suffix.lower() not in TABLES and not rec.reader(p, path):
        return None
    if path.suffix.lower() in (".csv", ".tsv"):
        return max(0, len(cells(path) or []) - 1)
    try:
        return len(rec.table(p, path)[1])
    except Problem:
        return None


def figures(path):
    """The numbers in a file that is text, or None if it isn't."""
    if path.suffix.lower() not in WORDS:
        return None
    try:
        text = path.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError:
        return None
    if path.suffix.lower() in (".html", ".htm", ".xml"):
        text = html.unescape(re.sub(r"<[^>]*>", " ", text))
    text = text.replace("\u2212", "-").replace("\u2013", "-")
    return {
        abs(d)
        for m in FIGURE.findall(text)
        for x in {m, *m.split(",")}
        if (d := rec.number(x.replace(",", "").lstrip("0") or "0")) is not None
    }


def key_of(r, columns):
    """The columns that together tell the rows apart: those the person named, or a first column that is called an identifier."""
    said = r.get("id")
    if said == "none":
        return [], "nobody named a column that identifies a row"
    if said:
        names = [c.strip() for c in said.split(",")]
        if gone := [c for c in names if c not in columns]:
            raise Problem(
                f"{r['name']}: --id names no such column: {', '.join(gone)}. There are: {', '.join(columns)}"
            )
        return names, None
    first = columns[0]
    return (
        ([first], None)
        if re.search(r"(?i)(^|[_\s-])(id|identifier)$", first) or re.search(r"[a-z]I[dD]$", first)
        else ([], "no column is known to identify a row")
    )


def look(p, r):
    """What this record passes, what is wrong with it, and what couldn't be checked, each as a list of texts. The same files always give the same."""
    path = p.root / r["file"]
    columns, rows = rec.table(p, path)
    first = (
        2 if path.suffix.lower() in (".csv", ".tsv") else 1
    )  # rows are counted as a spreadsheet does, the header too
    passed, wrong, open_ = (
        [f"{many(len(rows), 'row')} with {many(len(columns), 'cell')} each"],
        [],
        [],
    )

    if bad := [n for n, k in collections.Counter(columns).items() if k > 1 or not n]:
        wrong.append("columns without a name of their own: " + ", ".join(repr(n) for n in bad))
    if not rows:
        wrong.append("the table has no rows")

    kinds = len(wrong)
    for j, c in enumerate(columns):
        seen = [(i, x[j]) for i, x in enumerate(rows, first) if x[j] is not None]
        odd = [(i, v) for i, v in seen if rec.number(v) is None]
        if c not in r.get("types", {}) and odd and len(odd) * 2 < len(seen):
            wrong.append(
                f"column {c} mixes numbers and text: {len(odd)} of {len(seen)} cells {'is' if len(odd) == 1 else 'are'} no number ({lines_of([i for i, _ in odd])}). "
                + (
                    "If that stands for an unknown value, leave the cell empty. "
                    if any(v.lower() in UNKNOWN for _, v in odd)
                    else ""
                )
                + f'If the column is meant as text: --type "{c}=String"'
            )
    if len(wrong) == kinds:
        passed.append("no column mixes numbers and text")
    if garbled := [i for i, x in enumerate(rows, first) if any("\ufffd" in (v or "") for v in x)]:
        wrong.append(f"letters were lost in {lines_of(garbled)}")
    if n := sum(v is None for x in rows for v in x):
        passed.append(f"{many(n, 'empty cell')}, entered as unknown")

    key, why = key_of(r, columns)
    if key:
        ks, name = [tuple(x[columns.index(c)] for c in key) for x in rows], " and ".join(key)
        lost, times = [i for i, k in enumerate(ks, first) if None in k], collections.Counter(ks)
        twice = [i for i, k in enumerate(ks, first) if None not in k and times[k] > 1]
        if lost:
            wrong.append(f"no {name} in {lines_of(lost)}")
        if twice:
            wrong.append(
                f'the same {name} more than once: {lines_of(twice)}. If that doesn\'t tell the rows apart, name the columns that do, or none: --id "COLUMN,COLUMN" or --id none'
            )
        if not lost and not twice:
            passed.append(f"every row has its own {name}")
    else:
        open_.append(f"identifiers, since {why}")
    if same := len(rows) - len(set(map(tuple, rows))):
        passed.append(f"{many(same, 'row repeats', 'rows repeat')} an earlier one in every cell")

    # against the files it was made from
    ran = r.get("run")
    named = (
        [p.root / f for f, _ in ran["inputs"]]
        if ran
        else [f for f in rec.originals(p, r) if f != path]
    )
    for f in named:
        if not f.is_file():
            continue
        if bad := uneven(f):
            wrong.append(bad)
        elif f.suffix.lower() in (".csv", ".tsv"):
            passed.append(f"every row of {f.name} has the same number of cells")
    lengths = [length(p, f) for f in named]
    if named and None not in lengths:
        n, of = (
            sum(lengths),
            named[0].name if len(named) == 1 else f"the {len(named)} original files",
        )
        if n == len(rows):
            passed.append(f"as many rows as {of}")
        elif ran:
            open_.append(
                f"why {of} {'has' if len(named) == 1 else 'have'} {many(n, 'row')}, since a program may add up or leave out"
            )
        else:
            wrong.append(
                f"{many(len(rows), 'row')}, and {of} {'has' if len(named) == 1 else 'have'} {n}"
            )
    elif named and not ran:
        open_.append("the number of rows against the original, which is no table")

    if r.get("read_by"):
        there = [figures(f) for f in named]
        if None in there or not there:
            open_.append("whether the AI copied the values correctly")
        else:
            at, there = (
                columns.index("found_in") if "found_in" in columns else -1,
                set().union(*there),
            )
            bad = [
                (i, v)
                for i, x in enumerate(rows, first)
                for j, v in enumerate(x)
                if j != at and v and (d := rec.number(v)) is not None and abs(d) not in there
            ]
            if bad:
                wrong.append(
                    f"{many(len(bad), 'number')} that the AI wrote {'is' if len(bad) == 1 else 'are'} not in the original ({lines_of(sorted({i for i, _ in bad}))})"
                )
            else:
                passed.append("every number stands somewhere in the original")
            open_.append("whether each value stands in its right place")
    elif r.get("made_by"):
        open_.append("what the program that made the table does")
    elif r.get("fetched_from"):
        passed.append("the file is the one that was fetched")
    elif not ran:
        open_.append("the values against their source")
    if r.get("looked_by"):
        n = len(rows)
        passed.append(
            f"{r['looked_by']} was shown " + ("every row" if n <= 30 else f"25 of {n} rows")
        )
    return passed, wrong, open_


def mark(p, r):
    """A fingerprint of what was checked, so that a change is noticed."""
    files = [p.root / r["file"], *rec.originals(p, r)]
    return hashlib.sha256(
        json.dumps(
            [hashlib.sha256(f.read_bytes()).hexdigest() for f in files]
            + [r.get("types", {}), r.get("id"), r.get("looked_by")],
            sort_keys=True,
        ).encode()
    ).hexdigest()[:16]


def do(p, r):
    """Check it as it is now, and keep in its entry what was found. A reason that was given for other findings no longer counts."""
    passed, wrong, open_ = look(p, r)
    if not wrong or r.get("found", wrong) != wrong:
        r.pop("despite", None)
    for k in ("checked", "unchecked", "found", "checkup"):
        r.pop(k, None)
    r |= {
        "checked": passed,
        **({"unchecked": open_} if open_ else {}),
        **({"found": wrong} if wrong else {}),
        "checkup": f"{FORM}-{mark(p, r)}",
    }
    return r


def trouble(r):
    """What stands in the way of entering it, or None."""
    if not r.get("found") or r.get("despite"):
        return None
    return (
        f"{r['name']} is not entered, since the check found something:\n"
        + "\n".join(f"  ✗ {w}" for w in r["found"])
        + "\n"
        + HOW.format(r["name"])
    )


def told(r):
    """What a record says about its check."""
    if not r.get("checkup"):
        return ""
    out = "Checked by the tool when it was entered: " + "; ".join(r.get("checked", [])) + "."
    if r.get("found"):
        out += (
            " Found, and entered all the same: "
            + "; ".join(re.sub(r"\. If .*", "", w) for w in r["found"])
            + f". The reason given: {r.get('despite', 'none').rstrip('.')}."
        )
    if r.get("unchecked"):
        out += " Not checked: " + "; ".join(r["unchecked"]) + "."
    return " " + rec.comment(out)


def untrue(p, r):
    """Whether the entry says something else than the check finds. Only for the form of the check that this version of the tool knows."""
    if not r.get("checkup", "").startswith(f"{FORM}-"):
        return False
    if any(
        not (p.root / f).is_file() or hashlib.sha256((p.root / f).read_bytes()).hexdigest() != h
        for f, h in r.get("run", {}).get("inputs", [])
    ):
        return False  # they may change after the run
    passed, wrong, open_ = look(p, r)
    return (
        (r.get("checked", []), r.get("found", []), r.get("unchecked", [])) != (passed, wrong, open_)
        or bool(trouble(r))
        or r["checkup"] != f"{FORM}-{mark(p, r)}"
    )
