"""Signatures beside an entry, as many as people give it. Each names the fingerprint of what it is about, so one can be added years later and
the entry stays as it is. It says who signs and what they state. Anybody can sign, so their number means little: what counts is whether a
reader trusts the signer.

A signed statement is a JSON text and a signature on exactly that text (keys.py)."""

import json

from . import keys
from .project import Problem, write

STANDARD, MOST = "0.2", 5000
SAYS = {
    "made": "made it",
    "compared": "compared it with {0}",
    "source": "is its source, and says it is what they published{1}",
    "wrong": "says that it is wrong",
    "certified": "says that the Lean asks for what the words say",
    "fails": "says that it, or what it says as a condition, does not hold",
    "back": "takes an earlier signature back",
}
STAY = ("wrong", "certified", "fails")  # nobody can take these back
FIELDS = {"standard", "about", "says", "with", "rows", "why", "ai", "called", "tag", "keys", "when"}


def sign(key, called, about, says, with_="", rows="", why="", ai="", when=None):
    """A statement about these fingerprints, signed, now if no time is given. `key` is the person's own, as keys.own gives it. `ai` names the AI that says it, if none of a person's words are meant."""
    text = json.dumps(
        {
            "standard": STANDARD,
            "about": sorted(about),
            "says": says,
            "with": with_,
            "rows": rows,
            "why": why,
            "ai": ai,
            "called": called,
            "tag": key["tag"],
            "keys": key["keys"],
            "when": keys.now() if when is None else when,
        },
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    )
    return {
        "statement": text,
        "signature": keys.sign(key["private"], text.encode(), keys.STATEMENT),
    }


def read(item):
    """What a signed statement says, or None if its signature or its form isn't sound."""
    try:
        s = json.loads(item["statement"])
        if (
            set(s) != FIELDS
            or s["standard"] != STANDARD
            or s["says"] not in SAYS
            or not all(isinstance(s[k], str) for k in FIELDS - {"about", "keys"})
        ):
            return None
        if (
            not isinstance(s["about"], list)
            or not s["about"]
            or not all(isinstance(x, str) for x in s["about"])
            or s["when"]
            and not keys.TIME.fullmatch(s["when"])
        ):
            return None
        if keys.doubt(s["tag"], s["keys"]) or not keys.verified(
            s["keys"][-1]["key"], item["statement"].encode(), keys.STATEMENT, item["signature"]
        ):
            return None
        return {**s, "id": keys.fingerprint(item["statement"])}
    except (Problem, ValueError, KeyError, TypeError, AttributeError, RecursionError):
        return None


def sound(raw):
    """The signed statements in a published file that are what they say, each with its text."""
    try:
        items = json.loads(raw or b"[]")
    except (ValueError, RecursionError):
        return []
    out = {}
    for x in items[:MOST] if isinstance(items, list) else []:
        if s := read(x):
            out[s["id"]] = (s, {k: x[k] for k in ("statement", "signature")})
    return list(out.values())


def standing(items, known=()):
    """Those of them that count: not taken back by whoever signed, which nobody can do with what STAY names, and not signed with a key that this person knows was replaced by then, or that lost
    against another one. `known` are the lists of keys the person has seen for a tag, as (tag, keys)."""
    seen = {}
    for t, ks in known:
        seen.setdefault(t, []).append(ks)
    unsure = [s for s, _ in items if s["tag"] in seen]
    out = {
        s["id"]
        for s, ok in zip(
            unsure, keys.counting([(seen[s["tag"]], s["keys"], s["when"]) for s in unsure])
        )
        if not ok
    }
    gone = {(s["tag"], i) for s, _ in items if s["says"] == "back" for i in s["about"]}
    return [
        s
        for s, _ in items
        if s["says"] != "back"
        and (s["says"] in STAY or (s["tag"], s["id"]) not in gone)
        and s["id"] not in out
    ]


def about(statements, fingerprint, maker, names=None):
    """What people state about one entry, a line each. The maker's own word that they made it is no news."""
    from .share import one_line  # which is above this file

    out = []
    for s in sorted(statements, key=lambda s: s["when"]):
        if fingerprint not in s["about"] or s["says"] == "made":
            continue
        rows = f" ({one_line(s['rows'], 60)} rows)" if s["rows"] else ""
        who = one_line((names or {}).get(s["tag"]) or s["called"], 60) + (
            f", through an AI, {one_line(s['ai'], 60)}" if s["ai"] else ""
        )
        why = (
            f": {one_line(s['why'], 200) or 'it is not known why'}"
            if s["says"] in ("wrong", "fails")
            else ""
        )
        out.append(
            f"{who} (tag {s['tag']}{', its maker' if s['tag'] == maker else ''}) {SAYS[s['says']].format(one_line(s['with'], 120), rows)}{rows if s['says'] == 'compared' else ''}{why}, signed {s['when'][:10] or 'on a day that is not known'}"
        )
    return out


def folder(p):
    return p.root / "signatures"


def kept(p):
    """The signed statements that this project keeps, its own and those that others sent. They are published with it."""
    out = []
    for f in sorted(folder(p).glob("*.json")):
        try:
            x = json.loads(f.read_text(encoding="utf-8"))
        except ValueError:
            x = None
        if not read(x):
            raise Problem(
                f"signatures/{f.name} is not a signed statement, or was changed. Take it out, or get it again from whoever signed it"
            )
        out.append(x)
    return out


def keep(p, item):
    s = read(item)
    f = folder(p) / f"{s['tag'][:8]}-{s['id'][:12]}.json"
    write(f, json.dumps(item, indent=1, ensure_ascii=False) + "\n")
    return f
