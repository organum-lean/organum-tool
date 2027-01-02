"""Whose records an answer rests on, and which AI helped. A challenge says what it allows in definitions beside it:

  def LivelyPond_people : List String := ["8c1f0b…"]      only records these people entered
  def LivelyPond_sources : List String := ["clinicaltrials.gov"]   only records fetched from these sources
  def LivelyPond_compared_by : List String := ["8c1f0b…"]      only records that one of these people compared with its source
  def LivelyPond_no_ai : Bool := true      only work for which nobody names an AI

They are part of what a person certifies. This finds the facts; what is refused is Lean's (Organum/PlatformTrust.lean, and PlatformVerdict.lean for comparisons)."""

import json
import re

from .platform import allowed
from .project import Problem, script

TAG = re.compile(
    r"[0-9a-f]{32}|[a-z][a-z0-9-]*:[A-Za-z0-9][\w.@-]*", re.ASCII
)  # a maker's tag, or a place and an account there
ENDS = {"people": "_people", "sources": "_sources", "noAI": "_no_ai", "compared_by": "_compared_by"}
MADE = {
    "Answers": re.compile(r"(?m)^/-! An answer to .*?\. Made with (.+)\. -/$"),
    "Proved": re.compile(r"(?m)^/-! A result\. Made with (.+)\. -/$"),
    "Asked": re.compile(r"(?m)^Written with (.+)\. -/$"),
}
WRITTEN = r"(?:(?!-/).)*?\bWritten with ([^\n]+?)\.\s*-/"  # at the end of the words above a definition, or of a note `/-! ... -/` for its whole file
ABOVE, NOTE = re.compile(r"\A/--" + WRITTEN, re.S), re.compile(r"/-!" + WRITTEN, re.S)


def whose(p, names):
    return (
        {d["name"]: d for d in p.lean_json(script("Whose"), *p.all_modules(), "--", *names)}
        if names
        else {}
    )


def limits(p, index, challenges):
    """What each of these challenges allows, for those that say: {"people": tags or None, "sources": sources or None}."""
    there = {e["name"] for e in index}
    beside = [(c, k, c + end) for c in challenges for k, end in ENDS.items() if c + end in there]
    read, out = whose(p, [n for *_, n in beside]), {}
    for c, k, n in beside:
        if k == "noAI":
            if (given := read.get(n, {}).get("flag")) is None:
                raise Problem(f"{n} must be true or false")
            if given:
                out.setdefault(c, {"people": None, "sources": None})[k] = True
            continue
        given = read.get(n, {}).get("lists")
        if given is None:
            raise Problem(f'{n} must be a list of texts, such as ["8c1f0b…"]')
        bad = [
            x
            for x in given
            if not (
                TAG.fullmatch(x)
                if k in ("people", "compared_by")
                else re.fullmatch(r"[a-z0-9][a-z0-9.-]*\.[a-z]+", x)
            )
        ]
        if bad:
            raise Problem(
                f"{n}: {bad[0]!r} is not "
                + (
                    "somebody's tag of 32 letters and digits. It stands in each of their records, and `organum show me` shows yours"
                    if k in ("people", "compared_by")
                    else "a source's address without https://, such as clinicaltrials.gov"
                )
            )
        out.setdefault(c, {"people": None, "sources": None})[k] = given
    return out


def helped(p, module):
    """The AIs that are said to have helped with an answer, or to have written a challenge, from the line the tool wrote above it."""
    f = p.modules().get(module)
    m = f and f.parent.name in MADE and MADE[f.parent.name].search(f.read_text(encoding="utf-8"))
    return [m[1]] if m else []


def helped_behind(p, module):
    """The same, with those that helped with the answers and results that it is built on."""
    mods, seen, todo = p.modules(), set(), [module]
    while todo:
        if (m := todo.pop()) in mods and m not in seen:
            seen.add(m)
            todo += re.findall(r"(?m)^import (\S+)", mods[m].read_text(encoding="utf-8"))
    return sorted(
        {x for m in seen if mods[m].parent.name in ("Answers", "Proved") for x in helped(p, m)}
    )


def writers(p, index):
    """The AIs that are said to have written each declaration of this project: in its own words, or in a note for the whole file."""
    out, texts = {}, {m: f.read_text(encoding="utf-8") for m, f in p.modules().items()}
    for e in index:
        if not e["lines"] or e["module"] not in texts:
            continue
        own = "\n".join(texts[e["module"]].splitlines()[e["lines"][0] - 1 : e["lines"][1]])
        ais = [*helped(p, e["module"]), *NOTE.findall(texts[e["module"]]), *ABOVE.findall(own)]
        if ais:
            out[e["name"]] = list(dict.fromkeys(ais))
    return out


def authors(p, index):
    """Who wrote each definition, claim and challenge that can be used here, for a person to read. For what others published, Organum's check
    confirmed the tag, and which AI helped is what its author said."""
    from . import share  # which is above this file

    ais, recorded = writers(p, index), {f"Organum.{p.name}.{r['name']}" for r in p.records}
    with_ = lambda xs: f", written with {', '.join(xs)}" if xs else ""
    me = (
        f"{p.known.get(p.opened, p.opened)} ({p.opened}), in the project this is a copy of, unless it was changed here"
        if p.opened
        else p.who + (f" ({p.submitter})" if p.submitter not in ("", p.who) else "")
    )
    out = {
        e["name"]: me + with_(ais.get(e["name"]))
        for e in index
        if e["lines"] and e["name"] not in recorded
    }
    for k in share.used(p).values():
        for d in k.listing:
            if d["kind"] != "record":
                out[d["name"]] = (
                    f"{k.called(80)} ({k.tag}), in {k.project}{with_(k.wrote(d['name']))}"
                )
    return out


def grouped(by, names):
    """The same for these names together, one line for each author."""
    out = {}
    for n in names:
        if n in by:
            out.setdefault(by[n], []).append(n.rsplit(".", 1)[-1])
    return [f"{', '.join(sorted(ns))}: {who}" for who, ns in out.items()]


def by_ai(p):
    """What an AI is said to have made in this project: the names of records, and what the names in its answers start with."""
    return [f"Organum.{p.name}.{r['name']}" for r in p.records if r.get("read_by")] + [
        f"Organum.{p.name}.{'.'.join(m.split('.')[-2:])}." for m in tagged(p)
    ]


def tagged(p):
    """What to add behind the name of each answer that an AI is said to have made, by the answer's module."""
    return {
        m: f" (made with an AI: {', '.join(ais)})" for m in p.modules() if (ais := helped(p, m))
    }


def runs(p, index):
    """The records that are what a program gave, here and in what others published. Which ways in are a program's is Lean's to say."""
    from . import share  # which is above this file
    from .platform import shared

    routes = {e["name"]: e["intake"]["route"] for e in index if e["kind"] == "record"}
    routes |= {
        d["name"]: d["intake"]["route"]
        for k in share.used(p).values()
        for d in k.listing
        if d.get("intake")
    }
    return (
        {n for n, ran in zip(routes, shared(routes=list(routes.values()))["ran"]) if ran}
        if routes
        else set()
    )


def unknowns(run):
    """What isn't known of a program's run, in words. Lean says it."""
    from .platform import shared

    return shared(run=run)["unknowns"]


def origins(p, found):
    """Who entered each record, and where it was fetched, as far as somebody checked it: the tool, for this project's own
    records, and Organum's check, for those in Organum and those that people published. What another file says about itself is no proof."""
    from . import share  # which is above this file

    own, out, theirs = p.modules(), [], share.used(p)
    entered = {
        f"Organum.{p.name}.{r['name']}": r["submitter"] for r in p.records if r.get("submitter")
    }  # in a project that was opened; it can't be published as one's own
    here = {
        f"Organum.{p.name}.{r['name']}" for r in p.records
    }  # what `organum record` entered. Another file of the project can say anything
    readers = {f"Organum.{p.name}.{r['name']}": r["read_by"] for r in p.records if r.get("read_by")}
    for r in found["records"]:
        shared = (
            r["module"] not in own
            and (
                p.root
                / ".lake"
                / "packages"
                / "organum"
                / (r["module"].replace(".", "/") + ".lean")
            ).is_file()
        )
        by = theirs.get(
            (r["module"] or "").removeprefix("Used.")
        )  # only its own tag: the person allowed it
        known = (
            shared
            or r["name"] in here
            and r["module"] in own
            and r["submitter"] in (p.submitter, entered.get(r["name"]))
            or by
            and r["submitter"] == by.tag
        )
        route = r["route"] or ""
        reader = (
            re.search(
                r" Read from the original by an AI: (.*?)\.(?: |$)",
                by.bundle["words"].get(r["name"], ""),
            )
            if by
            else None
        )
        ais = (
            [*by.ais(), *([reader[1]] if reader else [])]
            if by
            else [readers[r["name"]]]
            if r["name"] in readers
            else []
        )
        out.append(
            {
                "ais": list(dict.fromkeys(ais)),
                "record": r["name"],
                "who": r["submitter"] if known else None,
                "source": route.removeprefix("fetch:")
                if known and not by and route.startswith("fetch:")
                else None,
            }
        )
    return out + [{"ais": [], "record": n, "who": None, "source": None} for n in found["made"]]


def comparisons(p, records):
    """Who compared each of these records with its source, with what and on which day: {record, who, source, day}. Only people count here: what an AI
    compared is shown elsewhere. For this project's own records that is what their author kept; what others say counts if they signed it."""
    from . import challenges as chal  # which are above this file
    from . import prints, share
    from . import records as rec
    from .cli import record_ids
    from .platform import organum

    index, prints_, theirs = p.index(organum() / "scripts" / "Entries.lean"), {}, share.used(p)
    ids, kept = record_ids(p, index)[0], rec.notes(p, "compared")
    out = [
        {"record": r, "who": n["who"], "source": n["source"], "day": n["when"][:10]}
        for r in records
        if (n := kept.get(ids.get(r))) and not n["ai"] and n.get("who")
    ]
    signed = [s for s in chal.objected(p) if s["says"] in ("compared", "source") and not s["ai"]]
    if signed:
        data, words = prints.project(p), {e["name"]: e.get("doc", "") for e in index}
        prints_ = {n: data.record(n, words[n]) for n in records if n in ids and n in words} | {
            n: r["fingerprint"] for k in theirs.values() for n, r in k.bundle["records"].items()
        }
    return out + [
        {"record": r, "who": s["tag"], "source": s["with"], "day": s["when"][:10]}
        for r in records
        for s in signed
        if prints_.get(r) in s["about"]
    ]


def open_to_all(l):
    """Whether a challenge takes records from anybody and from any source."""
    return not l or l["people"] is None and l["sources"] is None


def entered(p, index, challenge, limits):
    """The records of this project, of the work it uses, and those that the challenge names: {name: (who entered it and where it came from, for a person to read; whether the limits allow it)}."""
    from . import share  # which is above this file

    found = [
        {
            "name": e["name"],
            "module": e["module"],
            "submitter": e["intake"]["submitter"],
            "route": e["intake"]["route"],
        }
        for e in index
        if e["kind"] == "record" and not e["module"].startswith("Used.")
    ]
    theirs = share.used(p)
    found += [
        {
            "name": d["name"],
            "module": f"Used.{k.key}",
            "submitter": d["intake"]["submitter"],
            "route": d["intake"]["route"],
        }
        for k in theirs.values()
        for d in k.listing
        if d.get("intake")
    ]
    there = {r["name"] for r in found}
    found += [
        r
        for r in whose(p, [challenge]).get(challenge, {"records": []})["records"]
        if r["name"] not in there
    ]
    out = {}
    for r, o in zip(found, origins(p, {"records": found, "made": []})):
        k = theirs.get(r["module"].removeprefix("Used."))
        who = (
            f"{k.called(80)} ({k.tag}), in {k.project}"
            if k
            else f"you ({o['who']})"
            if o["who"] and o["who"] == p.submitter
            else named(p, o["who"])
            if o["who"]
            else "somebody, and nothing shows who"
        )
        route = share.one_line(r["route"] or "", 200)
        came = (
            "it doesn't say from where"
            if route in ("", "<not a literal>")
            else "typed in by hand"
            if route == "manual"
            else route
        )
        more = "".join(
            f". {x}"
            for x in (
                [f"Organum's check: {k.compared(r['name'])}"] if k and k.compared(r["name"]) else []
            )
            + (k.stated(r["name"], share.known(share.notes(p)["people"]), p.known) if k else [])
        )
        out[r["name"]] = (
            f"{r['name'].rsplit('.', 1)[-1]}: entered by {who}. Source: {came}{more}",
            not limits or not allowed(json.dumps({"noAI": False, **limits}), "[]", json.dumps([o])),
        )
    return out


def refusals(p, asked):
    """Why each of these declarations doesn't count, if it doesn't. `asked` are (name, limits) pairs."""
    asked = [(n, l) for n, l in asked if l]
    found = whose(p, sorted({n for n, _ in asked}))
    out = {}
    for n, l in asked:
        if why := [
            named(p, w.replace("it rests on Organum.", "it rests on "))
            for w in allowed(
                json.dumps({"noAI": False, **l}),
                json.dumps(helped(p, found[n].get("module"))),
                json.dumps(origins(p, found[n])),
            )
        ]:
            out[n] = "; ".join(why)
    return out


def named(p, text):
    """The same text, with the name of whoever we know after each tag."""
    return re.sub(
        "|".join(rf"{re.escape(t)}(?![\w.@-])" for t in p.known if t) or r"(?!)",
        lambda m: f"{m[0]} ({p.known[m[0]]})",
        text,
    )


def lines(p, l):
    """What a challenge allows, for a person to read."""
    if not l:
        return ["It may rest on anybody's records, from any source."]
    out = []
    if l["people"] is None and l["sources"] is None:
        out.append("It may rest on anybody's records, from any source.")
    if l["people"] is not None:
        out.append(
            "It may rest only on records entered by: "
            + (", ".join(named(p, t) for t in l["people"]) or "nobody")
        )
    if l["sources"] is not None:
        out.append(
            "It may rest only on records fetched from: " + (", ".join(l["sources"]) or "nowhere")
        )
    if l.get("compared_by") is not None:
        out.append(
            "Each record behind it must have been compared with its source by one of: "
            + (", ".join(named(p, t) for t in l["compared_by"]) or "nobody")
        )
    if l.get("noAI"):
        out.append(
            "It asks for work without an AI: what somebody says an AI helped to make doesn't count. Whoever used one and doesn't say so isn't found out"
        )
    return out
