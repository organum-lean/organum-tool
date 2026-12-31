"""Signatures beside an entry, as many as people give it. Each names the fingerprint of what it is about, so one can be added years later and
the entry stays as it is. It says who signs and what they state. Anybody can sign, so their number means little: what counts is whether a
reader trusts the signer.

A signed statement is a JSON text and a signature on exactly that text (keys.py)."""
import json

from . import keys
from .project import Problem, write

STANDARD, MOST = "0.1", 5000
SAYS = {"made": "made it", "compared": "compared it with {0}", "source": "is its source, and says it is what they published{1}", "wrong": "says that it is wrong: {0}", "back": "takes an earlier signature back"}
FIELDS = {"standard", "about", "says", "with", "rows", "called", "tag", "keys", "when"}


def sign(key, called, about, says, with_="", rows=""):
    """A statement about these fingerprints, signed. `key` is the person's own, as keys.own gives it."""
    text = json.dumps({"standard": STANDARD, "about": sorted(about), "says": says, "with": with_, "rows": rows, "called": called, "tag": key["tag"], "keys": key["keys"], "when": keys.now()},
                      ensure_ascii=False, separators=(",", ":"), sort_keys=True)
    return {"statement": text, "signature": keys.sign(key["private"], text.encode(), keys.STATEMENT)}


def read(item):
    """What a signed statement says, or None if its signature or its form isn't sound."""
    try:
        s = json.loads(item["statement"])
        if set(s) != FIELDS or s["standard"] != STANDARD or s["says"] not in SAYS or not all(isinstance(s[k], str) for k in FIELDS - {"about", "keys"}): return None
        if not isinstance(s["about"], list) or not s["about"] or not all(isinstance(x, str) for x in s["about"]) or not keys.TIME.fullmatch(s["when"]): return None
        if keys.doubt(s["tag"], s["keys"]) or not keys.verified(s["keys"][-1]["key"], item["statement"].encode(), keys.STATEMENT, item["signature"]): return None
        return {**s, "id": keys.fingerprint(item["statement"])}
    except (Problem, ValueError, KeyError, TypeError, AttributeError, RecursionError): return None


def sound(raw):
    """The signed statements in a published file that are what they say, each with its text."""
    try: items = json.loads(raw or b"[]")
    except (ValueError, RecursionError): return []
    out = {}
    for x in items[:MOST] if isinstance(items, list) else []:
        if s := read(x): out[s["id"]] = (s, {k: x[k] for k in ("statement", "signature")})
    return list(out.values())


def standing(items, known=()):
    """Those of them that count: not taken back by whoever signed, which nobody can do with a mark that something is wrong, and not signed with a key that this person knows was replaced by then.
    `known` are the keys the person has seen for a tag, as (tag, keys)."""
    known = dict(known)
    gone = {(s["tag"], i) for s, _ in items if s["says"] == "back" for i in s["about"]}
    def replaced(s):
        seen, mine = known.get(s["tag"], []), len(s["keys"])
        return any(a["key"] != b["key"] for a, b in zip(seen, s["keys"])) or len(seen) > mine and seen[mine]["since"] <= s["when"]
    return [s for s, _ in items if s["says"] != "back" and (s["says"] == "wrong" or (s["tag"], s["id"]) not in gone) and not replaced(s)]


def about(statements, fingerprint, maker, names=None):
    """What people state about one entry, a line each. The maker's own word that they made it is no news."""
    from .share import one_line      # which is above this file
    out = []
    for s in sorted(statements, key=lambda s: s["when"]):
        if fingerprint not in s["about"] or s["says"] == "made": continue
        rows = f" ({one_line(s['rows'], 60)} rows)" if s["rows"] else ""
        who = one_line((names or {}).get(s["tag"]) or s["called"], 60)
        out.append(f"{who} (tag {s['tag']}{', its maker' if s['tag'] == maker else ''}) {SAYS[s['says']].format(one_line(s['with'], 120), rows)}{rows if s['says'] == 'compared' else ''}, signed {s['when'][:10]}")
    return out


def folder(p): return p.root / "signatures"


def kept(p):
    """The signed statements that this project keeps, its own and those that others sent. They are published with it."""
    out = []
    for f in sorted(folder(p).glob("*.json")):
        try: x = json.loads(f.read_text(encoding="utf-8"))
        except ValueError: x = None
        if not read(x): raise Problem(f"signatures/{f.name} is not a signed statement, or was changed. Take it out, or get it again from whoever signed it")
        out.append(x)
    return out


def keep(p, item):
    s = read(item)
    f = folder(p) / f"{s['tag'][:8]}-{s['id'][:12]}.json"
    write(f, json.dumps(item, indent=1, ensure_ascii=False) + "\n")
    return f
