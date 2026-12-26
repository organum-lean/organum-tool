"""Whose records an answer rests on. A challenge says whom it allows in two definitions beside it, plain lists of texts:

  def LivelyPond_people : List String := ["github:110793315"]      only records these people entered
  def LivelyPond_sources : List String := ["clinicaltrials.gov"]   only records fetched from these sources

They are part of what a person certifies. This finds the facts; what is refused is Lean's (core/Trust.lean)."""
import json, re, urllib.error, urllib.parse, urllib.request

from .platform import allowed
from .project import HERE, Problem

TAG = re.compile(r"[a-z][a-z0-9-]*:[A-Za-z0-9][\w.@-]*", re.ASCII)      # a place and an account there. GitHub is only the first place
GITHUB = re.compile(r"github:[1-9]\d{0,18}")
ENDS = {"people": "_people", "sources": "_sources"}


def whose(p, names): return {d["name"]: d for d in p.lean_json(HERE / "Whose.lean", *p.modules(), "--", *names)} if names else {}


def limits(p, index, challenges):
    """What each of these challenges allows, for those that say: {"people": tags or None, "sources": sources or None}."""
    there = {e["name"] for e in index}
    beside = [(c, k, c + end) for c in challenges for k, end in ENDS.items() if c + end in there]
    read, out = whose(p, [n for *_, n in beside]), {}
    for c, k, n in beside:
        given = read.get(n, {}).get("lists")
        if given is None: raise Problem(f"{n} must be a list of texts, such as [\"github:110793315\"]")
        bad = [x for x in given if not (TAG.fullmatch(x) if k == "people" else re.fullmatch(r"[a-z0-9][a-z0-9.-]*\.[a-z]+", x))]
        if bad: raise Problem(f"{n}: {bad[0]!r} is not " + ("a tag, such as github:110793315. `organum who NAME` finds somebody's" if k == "people" else "a source's address without https://, such as clinicaltrials.gov"))
        out.setdefault(c, {"people": None, "sources": None})[k] = given
    return out


def origins(p, found):
    """Who entered each record, and where it was fetched, as far as somebody checked it: the tool, for this project's own
    records, and Organum's check, for those in Organum. What another file says about itself is no proof."""
    own, out = p.modules(), []
    for r in found["records"]:
        shared = r["module"] not in own and (p.root / ".lake" / "packages" / "organum" / (r["module"].replace(".", "/") + ".lean")).is_file()
        known = shared or r["module"] in own and r["submitter"] == p.submitter
        route = r["route"] or ""
        out.append({"record": r["name"].removeprefix("Organum."), "who": r["submitter"] if known else None, "source": route.removeprefix("fetch:") if known and route.startswith("fetch:") else None})
    return out + [{"record": n.removeprefix("Organum.") + " (made without being entered)", "who": None, "source": None} for n in found["made"]]


def refusals(p, asked):
    """Why each of these declarations doesn't count, if it doesn't. `asked` are (name, limits) pairs."""
    asked = [(n, l) for n, l in asked if l]
    found = whose(p, sorted({n for n, _ in asked}))
    out = {}
    for n, l in asked:
        if why := [named(p, w) for w in allowed(json.dumps(l), json.dumps(origins(p, found[n])))]: out[n] = "; ".join(why)
    return out


def named(p, text):
    """The same text, with the name of whoever we know after each tag."""
    return re.sub("|".join(rf"{re.escape(t)}(?![\w.@-])" for t in p.known if t) or r"(?!)", lambda m: f"{m[0]} ({p.known[m[0]]})", text)


def lines(p, l):
    """What a challenge allows, for a person to read."""
    if not l: return ["It may rest on anybody's records, from any source."]
    out = []
    if l["people"] is not None: out.append("It may rest only on records entered by: " + (", ".join(named(p, t) for t in l["people"]) or "nobody"))
    if l["sources"] is not None: out.append("It may rest only on records fetched from: " + (", ".join(l["sources"]) or "nowhere"))
    return out


def lookup(who):
    """(tag, name now) of a GitHub account, by its name or its tag. Names change and are given to others; the number doesn't."""
    if not (GITHUB.fullmatch(who) or re.fullmatch(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})", who)): raise Problem(f"{who!r} is neither a GitHub name nor a tag such as github:110793315")
    url = "https://api.github.com/" + (f"user/{who[7:]}" if GITHUB.fullmatch(who) else f"users/{who}")
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "organum"}), timeout=30) as r: j = json.loads(r.read())
        return f"github:{int(j['id'])}", str(j["login"])
    except urllib.error.HTTPError as e:
        if e.code == 404: raise Problem(f"GitHub has no account {who}")
        raise Problem(f"GitHub answered {e.code}, so {who} could not be looked up. Try again later")
    except (OSError, ValueError, KeyError, TypeError): raise Problem(f"GitHub could not be reached to look up {who}")
