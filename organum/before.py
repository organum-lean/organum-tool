"""Answers to challenges, put to use: [before] in organum.toml says when one runs, and on which data.

The challenge says what such an answer must do, so nothing about it is fixed here. What it gives is text for a person to read:
it is never taken as a yes, a proof or a reason to refuse. One that can't run is named, and the command goes on without it."""
from . import challenges as chal
from .project import HERE, Problem

MOMENTS = ("certify",)


def listed(p, moment):
    said = p.before.get(moment, [])
    said = [said] if isinstance(said, str) else said
    if not isinstance(said, list) or not all(isinstance(x, str) and x.strip() for x in said):
        raise Problem(f"organum.toml: [before] {moment} is an answer applied to data, such as \"ask reports.value\", or a list of these")
    return said


def run(p, moment, stated):
    """What each answer listed for this moment says, or why it was not run. `stated` are the certified challenges as they are now."""
    exprs = listed(p, moment)
    if not exprs: return []
    good = {s["name"]: s for s in stated if s["same"]}
    here = f"Organum.{p.name}"
    # accepted answers have a namespace each, so that people can write their short names
    opens = sorted({n.rsplit(".", 1)[0] for s in good.values() for n in s["answers"] if n.startswith(f"{here}.Answers.")})
    got = p.lean_json(HERE / "Before.lean", *p.modules(), "--", here, *opens, "--", *good, "--", *exprs)
    return [{"text": x, **g, **({"certified": good[g["challenge"]]["certified"]} if "challenge" in g else {})} for x, g in zip(exprs, got, strict=True)]


def plain(s):
    """Text on one line, without anything that could move the cursor and cover what the person has to read."""
    s = "".join(c if c.isprintable() else " " for c in s)
    return s if len(s) <= 300 else s[:300] + " ..."


def lines(ran, most=20):
    for r in ran:
        if "why" in r: yield f"! {r['text']} was not run: {plain(r['why'])}"; continue
        name = r["answer"].rsplit(".", 1)[-1]
        for s in r["says"][:most]: yield f"{name}: {plain(s)}"
        if len(r["says"]) > most: yield f"{name}: and {len(r['says']) - most} more"


def used(p, stated):
    """For the check: what runs when, and what it was proved to do."""
    for m in MOMENTS:
        for r in run(p, m, stated):
            yield f"  ! {r['text']} will not run before {m}: {plain(r['why'])}" if "why" in r else \
                f"  before {m}: {r['text']}, proved to meet {chal.brief(r['challenge'])}, {r['certified']}"
