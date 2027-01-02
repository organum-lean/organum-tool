"""After a correction: which claims still hold, which are false now, and which need a new proof.

Lean stops at the first file it doesn't accept, and says nothing about the files that import it. Here they are all read again
with the failed proofs left out, so that every claim gets an answer."""

import hashlib
import json
import os
import re
import shutil
import tempfile
from contextlib import contextmanager
from pathlib import Path

from . import base
from .project import HERE, build, run, write
from .why import ask, explain, short, undecided


def kept(p):
    return p.root / ".organum" / "records.json"


def keep(p, by_name, claims):
    """Remember what a check that passed found: each record's id, each claim's records, and the files as they were."""
    write(
        kept(p),
        json.dumps(
            {
                "records": by_name,
                "claims": {c["name"]: c["records"] for c in claims},
                "files": {m: digest(f) for m, f in p.modules().items()},
            },
            indent=1,
        )
        + "\n",
    )


def last(p):
    try:
        return json.loads(kept(p).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()[:16]


def corrected(before, by_name):
    """The records that say something else than at the last check that passed."""
    return [n for n, i in before["records"].items() if n in by_name and by_name[n] != i]


def names(ns, most=12):
    ns = [n.removeprefix("Organum.") for n in ns]
    return ", ".join(ns[:most]) + (f" and {len(ns) - most} more" if len(ns) > most else "")


def count(n, one, many):
    return f"{n} {one if n == 1 else many}"


def held(before, by_name, claims):
    """One line for a check that passed after a correction."""
    fixed = corrected(before, by_name)
    if not fixed:
        return None
    on = [c for c in claims if set(c["records"]) & set(fixed)]
    return f"✓ corrected {names(short_names(fixed))}: " + (
        f"{count(len(on), 'claim rests', 'claims rest')} on it, and Lean proved {'it' if len(on) == 1 else 'each'} again"
        if on
        else "no claim rests on it"
    )


def short_names(ns):
    return [n.rsplit(".", 1)[-1] for n in ns]


def failed_modules(p, output):
    """The modules Lean refused and those that import them, each after what it imports; None if Lake didn't say."""
    mods = p.modules()
    bad = {m for m in re.findall(r"(?m)^✖ \[\d+/\d+\] \w+ ([\w.«»]+)", output) if m in mods}
    needs = {
        m: [
            i
            for i in re.findall(
                r"(?m)^\s*(?:public )?(?:meta )?import (?:all )?(\S+)",
                f.read_text(encoding="utf-8"),
            )
            if i in mods
        ]
        for m, f in mods.items()
    }
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for i in needs[m]:
            visit(i)
        order.append(m)
        if any(i in bad for i in needs[m]):
            bad.add(m)

    for m in mods:
        visit(m)
    return [m for m in order if m in bad]


@contextmanager
def aside(p, challenge=None):
    """Build the project. Kept answers and results that Lean refuses, after a correction say, don't stand in the way of a new one: they are put aside while
    it is tried, and come back. If it was kept (`replaced`), those to the same challenge stay in the folder `fallen`, with whatever is built on them."""

    def ours(f, title=None):
        return re.search(
            r"(?m)^/-! (?:An answer to "
            + (re.escape(title) if title else r"\S+")
            + ("" if title else "|A result")
            + r")\.(?: Made with .+\.)? -/$",
            f.read_text(encoding="utf-8"),
        )

    if p.mathlib:
        base.ready(p.root)
    out, mods, told = (
        run(["lake", "build"], p.root),
        p.modules(),
        {"moved": [], "back": [], "replaced": False},
    )
    todo = failed_modules(p, out.stdout + out.stderr) if out.returncode else []
    moves = []
    if todo and all({"Answers", "Proved"} & {*mods[m].parts} and ours(mods[m]) for m in todo):
        gone = set()
        for m in todo:  # each after what it imports
            if (
                challenge
                and ours(mods[m], challenge.rsplit(".", 1)[-1])
                or gone & {*re.findall(r"(?m)^import (\S+)", mods[m].read_text(encoding="utf-8"))}
            ):
                gone.add(m)
        for m in todo:
            f = mods[m]
            to = p.root / "fallen" / f.name
            while to.exists():
                to = to.with_stem(to.stem + "_")
            to.parent.mkdir(exist_ok=True)
            shutil.move(f, to)
            moves.append((f, to, m in gone))
            if m not in gone:
                told["back"].append(f)
            else:
                told["moved"].append((f.stem, to.relative_to(p.root).as_posix()))
    try:
        if out.returncode:
            build(p.root, explain)
        yield told
    finally:
        for f, to, stays in moves:
            if not (told["replaced"] and stays):
                shutil.move(to, f)
        if moves and not any((p.root / "fallen").iterdir()):
            (p.root / "fallen").rmdir()


def report(p, output, entries, ids, found_out=None):
    """What a correction did to every claim, in words, or None if no record was corrected since the last check that passed.
    The same goes in `found_out`, if one is given, claim by claim."""
    before, mods = last(p), p.modules()
    if not before or not before["records"]:
        return None
    # every record sits in a Lean file of the project, so if none of those changed, no record did
    homes = {m for m in mods if before["files"].get(m) != digest(mods[m])}
    if not any(
        re.search(
            rf"(?<![\w.]){re.escape(n.rsplit('.', 1)[-1])}(?![\w'])",
            mods[m].read_text(encoding="utf-8"),
        )
        for m in homes
        for n in before["records"]
    ):
        return None
    todo = failed_modules(p, output)
    if not todo:
        return None
    out = run(["lake", "env"], p.root).stdout
    env = dict(l.split("=", 1) for l in out.splitlines() if "=" in l)
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        d = Path(d).resolve()
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(d), env.get("LEAN_PATH", "")])}
        built = p.root / ".lake" / "build" / "lib" / "lean"
        for m in set(mods) - set(todo):  # Lean looks for all of a library in one place
            for f in built.joinpath(*m.split(".")[:-1]).glob(m.split(".")[-1] + ".olean*"):
                to = d / f.relative_to(built)
                to.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(f, to)
        for m in todo:
            d.joinpath(*m.split(".")[:-1]).mkdir(parents=True, exist_ok=True)
        script = d / "Again.lean"
        write(
            script,
            "import Lean\n"
            + (HERE / "Why.lean").read_text(encoding="utf-8")
            + (HERE / "Again.lean").read_text(encoding="utf-8"),
        )
        lean = str(
            next(Path(l.split("=", 1)[1]) for l in out.splitlines() if l.startswith("LEAN="))
        )

        def lines(*a):
            got = run([lean, "--run", *map(str, a)], p.root, env=env)
            return (
                [json.loads(l) for l in got.stdout.splitlines() if l.startswith("{")]
                if not got.returncode
                else None
            )

        found = lines(script, d, *(f"{m}={mods[m]}" for m in todo), "--", *mods)
        index = found is not None and lines(entries, *mods)
        for m in {
            f["module"] for f in found or [] if "line" in f
        }:  # a false step inside a longer proof is said in words too
            ls = mods[m].read_text(encoding="utf-8").splitlines()
            at = [f for f in found if f.get("module") == m and undecided(ls, f["line"])]
            told = at and ask(p.root, ls, lambda f, *a: run([lean, *a, str(f)], p.root, env=env))
            for f in at:
                f["why"] = told.get(f["line"])
    if not index:
        return None
    index = [e for e in index if "name" in e]
    now = ids(index)
    fixed = corrected(before, now)
    if not fixed:
        return None
    why = {f["claim"]: f for f in found if "claim" in f}
    errors = [f for f in found if "line" in f]
    claims = {e["name"]: e for e in index if e["kind"] == "claim"}
    rests = {n: {*e["records"], *before["claims"].get(n, [])} for n, e in claims.items()}
    here = lambda e: (
        next(
            (
                x
                for x in errors
                if x["module"] == e["module"] and e["lines"][0] <= x["line"] <= e["lines"][1]
            ),
            None,
        )
        if e["lines"]
        else None
    )
    place = lambda e: (
        f"{mods[e['module']].relative_to(p.root).as_posix()}, line {(here(e) or {'line': e['lines'][0]})['line']}"
    )
    name = lambda n: n.removeprefix("Organum.")

    # the sentence above it is its author's, and nobody need read Lean to see what fell
    in_words = lambda n: f"        in words: {short(d)}\n" if (d := claims[n]["doc"]) else ""

    def false(n):
        w = why[n]
        sides = "".join(f"\n        {short(a)} is {short(b)}" for a, b in w["sides"])
        return (
            f"    {name(n)} ({place(claims[n])}) says:\n{in_words(n)}        {short(w['says'])}"
            + (f"\n      but{sides}" if sides else "")
        )

    def unproved(n):
        e, w = claims[n], why[n]
        seems = " It is true when run." if w["truth"] == "true" else ""
        if (x := here(e)) and (y := x.get("why")) and y["truth"] == "false":
            return f"    {name(n)} ({place(e)}). Its proof says:\n        {short(y['says'])}" + (
                "\n      but"
                + "".join(f"\n        {short(a)} is {short(b)}" for a, b in y["sides"])
                if y["sides"]
                else ""
            )
        if x := here(e):
            return f"    {name(n)} ({place(e)}).{seems} Lean says: {short(x['text'], 160)}"
        return (
            f"    {name(n)} ({place(e)}).{seems} It was proved from something that no longer holds"
        )

    def group(ns):
        no = [n for n in ns if n in why and why[n]["truth"] == "false"]
        new = [n for n in ns if n in why and n not in no]
        yes = [n for n in ns if n not in why]
        return yes, no, new

    def said(no, new):
        return (
            [f"  ✗ {count(len(no), 'is', 'are')} false now:", *map(false, no)] if no else []
        ) + (
            [f"  ? {count(len(new), 'needs', 'need')} a new proof:", *map(unproved, new)]
            if new
            else []
        )

    on = [n for n in claims if rests[n] & set(fixed)]
    on.sort(key=lambda n: (claims[n]["module"], claims[n]["lines"] or [0]))  # as they stand
    yes, no, new = group(on)
    text = [
        f"{names(short_names(fixed))} {'was' if len(fixed) == 1 else 'were'} corrected. "
        + f"Of the {count(len(on), 'claim', 'claims')} resting on {'it' if len(fixed) == 1 else 'them'}:"
    ]
    if yes:
        text.append(f"  ✓ {count(len(yes), 'still holds', 'still hold')}: {names(yes)}")
        if len(yes) <= 3:
            text += [in_words(n).rstrip("\n") for n in yes if claims[n]["doc"]]
    text += said(no, new)
    _, no, new = group([n for n in claims if n not in on])
    if no or new:
        text += ["Lean refuses other claims too:", *said(no, new)]
    lost = [n for n in before["claims"] if n not in claims]
    loose = [
        x
        for x in errors
        if not any(
            here(e) is x
            or e["module"] == x["module"]
            and e["lines"]
            and e["lines"][0] <= x["line"] <= e["lines"][1]
            for e in claims.values()
        )
    ]
    if loose:
        text += [
            "Lean refuses these too, and claims that use them can't be judged:",
            *(
                f"    {mods[x['module']].relative_to(p.root).as_posix()}, line {x['line']}: {short(x['text'], 160)}"
                for x in loose[:10]
            ),
        ]
    if lost:
        text.append(f"No longer in the project, or not readable: {names(lost)}")
    if found_out is not None:
        found_out.update(
            corrected=fixed,
            records=now,
            claims={
                n: {
                    "verdict": "proved"
                    if n not in why
                    else "refuted"
                    if why[n]["truth"] == "false"
                    else "unproved",
                    "but": [f"{short(a)} is {short(b)}" for a, b in why[n]["sides"]]
                    if n in why
                    else [],
                    "records": sorted(rests[n]),
                }
                for n in claims
            },
        )
    return "\n".join(text)
