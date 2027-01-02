"""Says in words why Lean refused a claim. Lean's own message for a false number is about its internals, so the failed
`decide` is replaced by a tactic that runs the statement and reports whether it is false and what its sides are."""

import json
import re
import tempfile
from pathlib import Path

from .project import HERE, run

FAILED = re.compile(r"^error: (.+?\.lean):(\d+):(\d+): (.*)$")


def explain(root, output, lean=None):
    """(what is false, in words; whether that covers every error Lean gave). `lean` runs Lean on a file in another way."""
    errors = [m for l in output.splitlines() if (m := FAILED.match(l))]
    spots = {}
    for m in errors:
        spots.setdefault(m[1], []).append((int(m[2]), int(m[3])))
    said, covered = [], 0
    for file, places in spots.items():
        path = Path(root) / file
        if not path.is_file():
            continue
        lines, found = path.read_text(encoding="utf-8").splitlines(), []
        for n, c in sorted(
            set(places), reverse=True
        ):  # from the end, so that earlier places stay put
            before = len(lines[n - 1]) if n <= len(lines) else 0
            if undecided(lines, n, c):
                found.append((n, c, len(lines[n - 1]) - before))
        if not found:
            continue
        covered += sum(any((n, c) == f[:2] for f in found) for n, c in places)
        answers = ask(root, lines, lean, columns=True)
        for n, c, _ in sorted(found):
            at = c + sum(
                more for m, b, more in found if m == n and b < c
            )  # where it stands after the changes before it on the line
            name = next(
                (
                    m[1]
                    for l in reversed(lines[:n])
                    if (m := re.search(r"\b(?:theorem|lemma|example)\s+([^\s:({\[]+)", l))
                ),
                "a claim",
            )
            start = next(
                (
                    i
                    for i in range(n - 1, -1, -1)
                    if re.search(r"\b(?:theorem|lemma|example)\b", lines[i])
                ),
                n - 1,
            )
            if not re.match(r"(?s)(?:(?!:=).)*:=\s*by\s*organum_why", "\n".join(lines[start:n])):
                name = f"a step in the proof of {name}"  # the claim itself may still be true
            said.append(words(name, f"{file}, line {n}", answers.get((n, at))))
    return said, bool(errors) and covered == len(errors)


def undecided(lines, n, at=None):
    """Put the tactic where a failed `decide` stands on line n; False if none stands there."""
    line = lines[n - 1] if n <= len(lines) else ""
    places = [
        m
        for m in re.finditer(r"(?<![\w.])decide\b(\s*\+\w+)*", line)
        if at is None or m.start() == at
    ]
    for m in reversed(places):
        line = line[: m.start()] + "organum_why" + line[m.end() :]
    if places:
        lines[n - 1] = line
    return bool(places)


def ask(root, lines, lean=None, columns=False):
    """What the tactic reports, by line of the file, or by line and column."""
    after = max(
        (i for i, l in enumerate(lines, 1) if re.match(r"(public )?(meta )?import\s", l)), default=0
    )
    extra = ["import Lean", *(HERE / "Why.lean").read_text(encoding="utf-8").splitlines()]
    text = "\n".join([extra[0], *lines[:after], *extra[1:], *lines[after:]]) + "\n"
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Why.lean"
        f.write_text(text, encoding="utf-8", newline="\n")
        out = (
            lean(f, "--json") if lean else run(["lake", "env", "lean", "--json", str(f)], root)
        ).stdout
    got = {}
    for l in out.splitlines():
        if "ORGANUM_WHY " not in l:
            continue
        m = json.loads(l)
        line = m["pos"]["line"] - len(extra)
        got[(line, m["pos"]["column"]) if columns else line] = json.loads(
            m["data"].split("ORGANUM_WHY ", 1)[1]
        )
    return got


def short(s, n=300):
    s = re.sub(r"\s+", " ", s)
    return s if len(s) <= n else s[:n] + " ..."


SLOW = "on texts `trim`, `trimAscii`, `splitOn` and `contains`, on lists `mergeSort`"


def words(name, place, a):
    if a is None:
        return f"{name} ({place}): `decide` cannot settle this. Lean must be able to compute it."
    sides = "".join(f"\n    {short(e)} is {short(v)}" for e, v in a["sides"])
    if a["truth"] == "false":
        return f"{name} is false ({place}). It says:\n    {short(a['says'])}" + (
            f"\n  but{sides}" if sides else ""
        )
    if a["truth"] == "true":
        return f"{name} is true when run, but too large for Lean to prove by `decide` ({place}). Some functions can't be computed inside a proof: {SLOW}. Use others, split it into smaller claims, or prove it another way."
    return f"{name} ({place}): `decide` cannot compute this:\n    {short(a['says'])}{sides}"
