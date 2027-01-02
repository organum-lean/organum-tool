"""All that an answer rests on, as data: for each sentence that it links to a statement, what that assumes, the records behind it, and where they came from.
The page, a pane in an editor and any other interface draw this, and decide nothing. What holds, and in which words, comes from show.py."""

import contextlib
import csv
import hashlib
import io
import json
import os
import re

from . import records as rec
from . import show
from .project import Problem, short

# A range is drawn only for these two definitions, letter for letter: the ends are thousandths. Anything else is shown as Lean has it.
RANGES = {"Exact95": "873be70be7bbc28f", "ComparedFairly": "53afe75a35a03992"}
HEADS = {
    "challenge": "A question, not an answer",
    "record": "A record",
    "word": "A definition",
}
PLACES = 8  # how many places in the original are named one by one

flat = lambda s: " ".join(str(s).split())


def check_again(p):
    """`organum check` in this project, from inside another command. Whether it failed, and what it said."""
    from . import cli  # which is above this file

    said, here = io.StringIO(), os.getcwd()
    os.chdir(p.root)
    try:
        with contextlib.redirect_stdout(said):
            try:
                failed = cli.check(type("Args", (), {"claims": False}))
            except Problem as e:
                failed = True
                print(f"✗ {e}")
    finally:
        os.chdir(here)
    return bool(failed), said.getvalue().strip()


def linked(p, text, check=True):
    """The answer with its links checked, as things stand now, and whether the last check is too old for that. If it is, and `check` allows it, the project is checked first."""
    if not show.named(text):
        return show.linked(p, text), False
    try:
        old = not show.facts(p)[2]
    except Problem:  # nothing was ever checked
        if not check:
            return None, True
        old = True
    if old and check:
        check_again(p)
        old = False
    return show.linked(p, text), old


# ---------------------------------------------------------------- records


def inside(p, path):
    """A file of the project, or None."""
    f = (p.root / path).resolve()
    return f if f.is_relative_to(p.root) and f.is_file() else None


def addresses(p):
    """For each fingerprint of a file, the web address it was opened at, if a closed project's log has it."""
    f, out = p.root / "trace" / "trace.jsonl", {}
    for l in f.read_text(encoding="utf-8").splitlines() if f.is_file() else []:
        s = json.loads(l)
        if s.get("door") in ("open", "shape"):
            out.setdefault(s["got"], s["asked"])
    return out


def source(p, words, to="", page=""):
    """Where something came from: words, and a web address or a file of the project that they lead to, if any."""
    if to.startswith("https://"):
        return {"words": words, "url": to}
    f = inside(p, to) if to else None
    return {
        "words": words,
        **({"file": f.relative_to(p.root).as_posix(), "page": page} if f else {}),
    }


def sources(p, r, rows, web):
    """Where a record came from: what its maker said, the addresses, the files kept, and the places in them."""
    out = [source(p, r["detail"])] if r.get("detail") else []
    if r.get("fetched_from"):
        out.append(source(p, r["fetched_from"], r["fetched_from"]))
    given = [f for f, _ in r.get("run", {}).get("inputs", []) if f.startswith("data/originals/")]
    files = [*r.get("originals", []), *given]
    for f in files:
        here = inside(p, f)
        got = hashlib.sha256(here.read_bytes()).hexdigest() if here else ""
        if got in web:
            out.append(source(p, web[got], web[got]))
        out.append(
            source(p, "the copy that was saved" if f.startswith("data/originals/") else f, f)
        )
    if rows and "found_in" in rows[0]:
        i, seen = rows[0].index("found_in"), {}
        for x in rows[1:]:
            if i < len(x):
                seen[x[i]] = seen.get(x[i], 0) + 1
        pdf = next((f for f in files if f.lower().endswith(".pdf")), "")
        for place, n in list(seen.items())[:PLACES]:
            at = re.match(r"(?:p\.|page)\s*(\d+)", place, re.I)
            words = f"{place} ({n} value{'s' * (n > 1)})"
            out.append(source(p, words, pdf, at[1]) if at else source(p, words))
        if len(seen) > PLACES:
            out.append(source(p, f"and {len(seen) - PLACES} more places"))
    return out


def records(p, names):
    """What there is to say of each of these records, by its full name."""
    if not names:
        return {}
    last, after, _ = show.facts(p)
    ids = {**{r["name"]: r["id"] for r in last["records"]}, **after.get("records", {})}
    own = {f"Organum.{p.name}.{r.get('name')}": r for r in p.records}
    marks, web, out = rec.notes(p, "retractions"), addresses(p), {}
    for v in show.views(p, names):
        n = v["full"]
        r, rest = own.get(n), v["rests"][0]
        data = inside(p, r["file"]) if r and r.get("file") else None
        rows = []
        if data and data.suffix == ".csv":
            rows = list(csv.reader(io.StringIO(data.read_text(encoding="utf-8-sig"))))
        mark = marks.get(ids.get(n)) if rest["wrong"] else None
        out[n] = {
            "title": rest["says"],
            "about": (r or {}).get("about") or flat(v["says"]),
            "bad": rest["wrong"],
            "marked": mark
            and {
                "by": mark.get("by") or "its maker",
                "when": mark["when"][:10],
                "reason": mark["reason"],
                "replacement": mark.get("replacement") or "",
            },
            "falls": v["falls"] if rest["wrong"] else [],
            # None for a record that this project doesn't describe, such as somebody else's
            "sources": sources(p, r, rows, web) if r else None,
            "compared": [rest["compared"]],
            "unseen": bool((r or {}).get("unseen")),
            "unknown": (r or {}).get("unknown", []),
            "says": flat(v["says"]),
            "rows": rows,
            "file": data.relative_to(p.root).as_posix() if data else "",
        }
    return out


# ---------------------------------------------------------------- statements


def known(words, name):
    """Whether the project's definition of this name is the very one that can be drawn as a range."""
    lean = next((flat(w["lean"]) for n, w in words.items() if short(n) == name), None)
    return lean and hashlib.sha256(lean.encode()).hexdigest()[:16] == RANGES[name]


def ranges(lean, words):
    """The ranges in an answer as (name or "", from, to) in thousandths. Empty if they aren't of a kind that is known here."""
    if not known(words, "Exact95"):
        return []
    if m := re.fullmatch(r"[\w.]+ \((\d+), (\d+)\)", lean):
        return [["", int(m[1]), int(m[2])]]
    if known(words, "ComparedFairly"):
        return [[n, int(a), int(b)] for n, a, b in re.findall(r"(\w+) := \((\d+), (\d+)\)", lean)]
    return []


def statement(v, words):
    """What one statement is, assumes and says in Lean. `words` are the definitions known here."""
    uses = {n: words[n] for n in v["uses"] if n in words}
    texts = [("", v["says"]), *((short(n), w["doc"]) for n, w in uses.items())]
    asked = [words[v["question"]]] if v["question"] in words else []
    return {
        "kind": "good"
        if v["holds"]
        else "none"
        if v["kind"] != "claim"
        else "bad"
        if v["state"] in ("refuted", "retracted", "absent")
        else "doubt",
        "head": HEADS.get(v["kind"], v["words"]),
        "says": flat(v["says"]),
        "asked": bool(v["question"]),
        "ranges": ranges(v["lean"], uses),
        # every sentence with an IF that stands in the question or in a definition it uses
        "assumes": [[n, m[0]] for n, t in texts for m in re.finditer(r"\bIF\b[^.]*\.?", flat(t))]
        if v["kind"] in ("claim", "challenge")
        else None,
        "certified": v["certified"],
        "typed": v["typed"],
        "lean": [x for x in (v["lean"], *(w["lean"] for w in [*asked, *uses.values()])) if x],
    }


def of(p, text, check=True):
    """Everything about an answer: {"stale", "text", "links": {address: ...}}. Without `text`, there is nothing to draw before a check."""
    got, stale = linked(p, text, check)
    if not got:
        return {"stale": stale}
    links = got["links"]
    if links:
        last = show.facts(p)[0]
        words = {w["name"]: w for w in [*last["words"], *last.get("others", [])]}
        names = dict.fromkeys(r["name"] for v in links.values() for r in v["rests"])
        behind = records(p, list(names))
        links = {
            to: {**v, **statement(v, words), "records": [behind[r["name"]] for r in v["rests"]]}
            for to, v in links.items()
        }
    return {"stale": stale, "text": got["text"], "links": links}


def pane(p, text, check=True):
    """The same for a pane, which has little room: no rows of data, and ranges in words."""
    found = of(p, text, check)
    for v in found.get("links", {}).values():
        v["ranges"] = [f"{n + ': ' if n else ''}{told(a, b)}" for n, a, b in v["ranges"]]
        v["records"] = [
            {k: x for k, x in r.items() if k not in ("rows", "file")} for r in v["records"]
        ]
    return found


def told(a, b):
    return f"{a / 10:.1f}% to {b / 10:.1f}%"
