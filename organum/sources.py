"""Comparing published records with where they came from, on GitHub's computers, where their maker can't change it. GitHub signs what this
finds, together with the rest of Organum's check, so it is the tool's own signature.

The record is made again from what its source gives today, in the same way as on its maker's computer. If it has the same fingerprint, every
value, every type and every word about it is what the tool makes of that source. Nothing of the maker's runs here."""

import hashlib
import json
import re
from pathlib import Path

from . import checkup, prints
from . import entering as ent
from . import records as rec
from .project import Problem, Project, build, write

MOST, LARGEST = (
    200,
    500_000_000,
)  # addresses asked for one published file, and bytes of all they give
RESULTS = ("source", "original", "form", "changed", "differs", "none")
KEPT = {
    "name",
    "file",
    "about",
    "from",
    "detail",
    "types",
    "originals",
    "made_by",
    "read_by",
    "asked",
    "fetched_from",
    "fetched_on",
    "original_sha256",
    "unknown",
    "looked_by",
    "looked_at",
    "unseen",
    "shape",
    *checkup.KEPT,
}


def told(p, r):
    """What a published file says about how the tool made a record, so that the check can make it again; None if it didn't make it."""
    f = rec.lean_file(p, r)
    if not r.get("checkup") or r.get("run") or r.get("made_from") or not f.is_file():
        return None
    alone = not (r.get("originals") or r.get("fetched_from")) and not rec.reader(
        p, p.root / r["file"]
    )  # the table is all there is
    return {
        "entry": {k: v for k, v in r.items() if k in KEPT},
        "day": rec.day_of(f),
        "types": rec.before(p, r),
        **({"table": (p.root / r["file"]).read_bytes().decode()} if alone else {}),
    }


def sound(m):
    """Whether what a file says about a record has a form that can be used, whoever wrote it."""
    if (
        not isinstance(m, dict)
        or not isinstance(m.get("entry"), dict)
        or not isinstance(m.get("day"), str)
        or not isinstance(m.get("table", ""), str)
    ):
        return False
    if not isinstance(m.get("types"), dict) or not all(
        isinstance(v, list) and len(v) == 2 and v[0] in ent.PEOPLE and isinstance(v[1], bool)
        for v in m["types"].values()
    ):
        return False
    e, texts = m["entry"], lambda x: isinstance(x, list) and all(isinstance(v, str) for v in x)
    lists = {"originals", "unknown", "checked", "unchecked", "found"}
    return (
        set(e) <= KEPT
        and re.fullmatch(r"\d{4}-\d\d-\d\d", m["day"], re.ASCII) is not None
        and texts([e.get("name"), e.get("file"), e.get("about"), e.get("from")])
        and all(
            texts([v] if k == "originals" and isinstance(v, str) else v)
            if k in lists
            else isinstance(v, bool)
            if k == "unseen"
            else isinstance(v, dict) and all(t in ent.PEOPLE for t in v.values())
            if k == "types"
            else isinstance(v, str)
            for k, v in e.items()
        )
    )


def why_not(m):
    """Why a record can't be made again here, or None."""
    if not m:
        return "the tool didn't make it from a file alone, or it is what a program gave, and the check runs no program"
    if not sound(m):
        return "what its file says about how it was made can't be read"
    e = m["entry"]
    if not e.get("checkup", "").startswith(f"{checkup.FORM}-"):
        return "another version of the tool checked it when it was made"
    if e.get("shape"):
        return "its rows have a form that its author wrote in Lean"
    if not e.get("fetched_from") and "table" not in m:
        return "its original is a file that only its author has"
    if Path(e["file"]).suffix.lower() not in rec.FORMATS:
        return "its author's own program reads this kind of file"


def compare(b, folder, get=None):
    """For each record of a published file, what comparing it with its source gave: {name: {"result": one of RESULTS, "says": in words}}."""
    out, given, again, name = {}, {}, {}, b["project"]

    def say(n, result, says):
        out[n] = {"result": result, "says": says}

    for n, r in b["records"].items():
        m = r.get("made")
        if no := why_not(m):
            say(n, "none", f"not compared with a source: {no}")
            continue
        e = m["entry"]
        url = e.get("fetched_from")
        if not url:
            again[n] = (e, m["table"].encode(), None)
            continue
        host = ent.host(url)
        if url not in given:
            if len(given) == MOST:
                say(
                    n,
                    "none",
                    f"not compared with a source: only the first {MOST} addresses of a project are asked",
                )
                continue
            if sum(len(x) for x in given.values() if isinstance(x, bytes)) > LARGEST:
                say(
                    n,
                    "none",
                    "not compared with a source: the sources of this project are too large together",
                )
                continue
            try:
                given[url] = (get or ent.fetch)(url)[0]
            except Problem as x:
                given[url] = x
        if isinstance(given[url], Problem):
            say(n, "none", f"not compared with a source: {ent.plain(str(given[url]), 200)}")
            continue
        same = hashlib.sha256(given[url]).hexdigest() == e.get("original_sha256")
        if not same:
            say(
                n,
                "changed",
                f"{host} now gives something else than on {ent.plain(e.get('fetched_on', 'the day it was fetched'), 20)}, so it can't be compared",
            )
            continue
        if e.get("originals"):
            how = (
                f"an AI read it ({ent.plain(e['read_by'], 60)})"
                if e.get("read_by")
                else "a program of its author made the table"
            )
            say(
                n,
                "original",
                f"{host} still gives the same original. But {how}, and nobody checked that here",
            )
            continue
        again[n] = (e, given[url], host)
    for n, fingerprint in remade(
        name,
        b["maker"]["tag"],
        {n: (e, data, b["records"][n]["made"]) for n, (e, data, _) in again.items()},
        folder,
    ).items():
        host = again[n][2]
        if fingerprint != b["records"][n]["fingerprint"]:
            say(
                n,
                "differs",
                f"it is not what the tool makes of {'the file that ' + host + ' gives' if host else 'its table'}",
            )
        elif host:
            say(n, "source", f"every value is what {host} gives")
        else:
            say(
                n,
                "form",
                "its table has a sound form. There is no public source to compare its values with",
            )
    return {n: out[n] for n in b["records"]}


def remade(name, tag, wanted, folder):
    """The fingerprints of these records when they are made again from their data, by name; None for one that can't be."""
    from .platform import organum

    if not wanted:
        return {}
    write(folder / "lean-toolchain", (organum() / "lean-toolchain").read_text(encoding="utf-8"))
    write(
        folder / "lakefile.toml",
        f'name = "again"\ndefaultTargets = ["{name}"]\n\n[[require]]\nname = "organum"\npath = {json.dumps(organum().as_posix())}\n\n[[lean_lib]]\nname = "{name}"\nglobs = ["{name}.+"]\n',
    )
    head, entries = f'name = "{name}"\nsubmitter = "{tag}"\n\n', {}
    for i, (n, (e, data, _)) in enumerate(wanted.items()):
        file = (
            f"data/{i}{Path(e['file']).suffix.lower()}"  # never the path that somebody else wrote
        )
        (folder / "data").mkdir(exist_ok=True)
        (folder / file).write_bytes(data)
        entries[n] = {**e, "file": file}
    write(folder / "organum.toml", head + "\n".join(rec.entry(e) for e in entries.values()))
    p, words = Project(folder), {}
    for (n, (_, _, m)), r in zip(wanted.items(), p.records):
        try:
            if n.rsplit(".", 1)[-1] != r["name"] or not re.fullmatch(
                r"[a-z]\w*", r["name"], re.ASCII
            ):
                continue
            text = rec.lean_text(
                p, checkup.do(p, r), m["day"], old={k: tuple(v) for k, v in m["types"].items()}
            )
        except (Problem, ValueError, LookupError, TypeError, AttributeError):
            continue
        write(rec.lean_file(p, r), text)
        words[n] = (r["name"], re.findall(r"(?s)/--((?:(?!-/).)*)-/\s*def ", text)[-1])
    if not words:
        return dict.fromkeys(wanted)
    try:
        build(folder)
        data = prints.of([prints.exported(p)], name, tag)
    except Problem:
        return dict.fromkeys(wanted)
    return {
        n: data.record(f"Organum.{name}.{words[n][0]}", words[n][1]) if n in words else None
        for n in wanted
    }
