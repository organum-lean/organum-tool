"""One statement as a reader should see it, wherever it is drawn. What each state means, and its words, are Lean's (Organum/PlatformShown.lean);
this only finds the facts. A connector draws `lines` and decides nothing.

An AI links a sentence to its statement with `[sentence](organum:NAME)`. The link counts only once `linked` has checked it."""

import json
import re

from . import challenges as chal
from . import trust
from .platform import Log, files_hash
from .project import Problem, short

LINK = re.compile(r"\[((?:[^\[\]]|\[[^\[\]]*\])*)\]\(organum:([^\s()]*)\)")
CODE = re.compile(r"(```.*?(?:```|\Z)|~~~.*?(?:~~~|\Z)|`[^`\n]*`)", re.S)
OTHERS = re.compile(
    r"\b[A-Z]\w*_[0-9a-f]{32}\.\w+(?:\.\w+)*"
)  # a name in what other people published
ADDRESS = "https://organum.invalid/"  # a name nobody can own; a connector catches the press


def saved(p, name):
    try:
        return json.loads((p.root / ".organum" / name).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}


def facts(p):
    """The last check that passed Lean, what a correction since did, and whether the files are still what was read."""
    last, after, files = saved(p, "last.json"), saved(p, "again.json"), files_hash(p)
    if not last:
        raise Problem("no finished check to look in. Run `organum check` first")
    if after.get("files") != files:
        after = {}
    return last, after, bool(after) or p.last_check.is_file() and last["files"] == files


def pick(names, name):
    full = [n for n in names if n == name] or [n for n in names if n.endswith("." + name)]
    return (
        full[0] if len(full) == 1 else None
    )  # none, or more than one: not a statement we can show


def unchanged(p, c):
    """Whether all the Lean somebody certified is still written in the project, for when no check has read it since."""
    lean = "\n".join(f.read_text(encoding="utf-8") for f in p.modules().values())
    return all(t in lean for t in c["lean"])


def views(p, names):
    last, after, current = facts(p)
    claims, records = (
        {c["name"]: c for c in last["claims"]},
        {r["name"]: r for r in last["records"]},
    )
    words = {w["name"]: w for w in [*last["words"], *last.get("others", [])]}
    asks = {c["name"]: c for c in last["challenges"]}
    answers = {n: c for c in asks.values() for n in c["answers"]}
    ids = {**{n: r["id"] for n, r in records.items()}, **after.get("records", {})}
    retracted, kept = {*Log(p).ask()["retracted"], *last.get("fallen", {})}, chal.saved(p)
    found, certified = [], []

    def fact(n):
        c, now = claims.get(n), after.get("claims", {}).get(n)
        rests = (now or c or {"records": []})["records"]
        q = answers.get(n)
        found.append(
            {
                "verdict": "absent"
                if not c or after and not now
                else now["verdict"]
                if now
                else "proved",
                "current": current,
                "records": [ids[r] for r in rests if r in ids],
                "score": bool(q and not q["records"] and rests),
                "typed": bool(c and not rests and (c["typed"] or q)),
                "ran": any(records.get(r, {}).get("ran") for r in rests),
            }
        )
        return len(found) - 1

    out = []
    for name in names:
        full = pick({*claims, *records, *asks}, name) or pick(words, name)
        q = asks.get(full) or answers.get(full)
        v = {
            "name": chal.brief(full) if full else name,
            "kind": "record"
            if full in records
            else "challenge"
            if full in asks
            else "word"
            if full in words
            else "claim",
            "q": q,
            "full": full,
            "current": current,
        }
        if v["kind"] == "claim":
            v["own"] = fact(full)
        if v["kind"] == "challenge":
            v["answers"] = [(n, fact(n)) for n in q["answers"]]
        if q:
            c = kept.get(q["name"])
            if c and c.get("wrong"):
                c = kept[q["name"]] = (
                    None  # nobody's certification stands; `of` says who took theirs back
                )
            certified.append(
                [
                    c["ai"] if c else None,
                    bool(c)
                    and q["same"]
                    and (p.last_check.is_file() and current or unchanged(p, c)),
                ]
            )
            v["asked"] = len(certified) - 1
        v["rests"] = (
            [full]
            if full in records
            else (after.get("claims", {}).get(full) or claims.get(full) or q or {"records": []})[
                "records"
            ]
        )
        v["by"], v["word"] = last.get("authors", {}), words.get(full)
        v["also"] = (
            []
            if v["kind"] == "word"
            else [
                (n, fact(n))
                for n, c in claims.items()
                if set(c["records"]) & set(v["rests"])
                and n != full
                and n not in (q or {}).get("answers", [])
            ]
        )
        out.append(v)
    told, asked = Log(p).told(found, certified, last.get("fallen", {}))
    return [
        drawn(p, v, told, asked, claims, records, ids, after, retracted, kept, last) for v in out
    ]


def drawn(p, v, told, asked, claims, records, ids, after, retracted, kept, last):
    """The view as lines to draw: [mark, text, whether it is a doubt]. The title is always `Organum`."""
    state = told[v["own"]] if "own" in v else None
    lines, more = [], after.get("claims", {})
    mark = lambda s: "✓" if s[2] else "✗" if s[0] == "refuted" else "!"
    says = lambda n: chal.said(p, claims[n]["says"]) if n in claims else ""

    asks = {n: c["says"] for c in last["challenges"] for n in [*c["answers"], *c.get("fallen", {})]}
    about = lambda n: asks.get(n) or claims[n]["doc"]

    def claim(n, s, named):
        text = f"{named}{says(n)}" if s[2] or not says(n) else f"{s[1]}: {named}{says(n)}"
        lines.append([mark(s), text, not s[2]])
        lines.extend(["", f"{b} now", False] for b in more.get(n, {}).get("but", []))

    out = {
        "title": "Organum",
        "name": v["name"],
        "kind": v["kind"],
        "found": bool(v["full"]),
        "holds": bool(state and state[2]),
        "state": state[0] if state else "missing" if not v["full"] else v["kind"],
        "words": state[1] if state else "",
        "says": "",
        "lean": says(v["full"]),
        "lines": lines,
        # the same facts apart, for a program that draws more than lines
        "full": v["full"] or "",
        "question": v["q"]["name"] if v["q"] else "",
        "certified": [],
        "typed": [],
        "uses": [],
        "rests": [],
        "falls": [],
    }
    if not v["full"]:
        out["words"] = told[v["own"]][1]
        lines.append(["!", out["words"], True])
        if not v["current"]:
            lines.append(
                [
                    "",
                    "The last check is older than your newest changes. Run `organum check`, then look again",
                    False,
                ]
            )
        return out
    if v["kind"] == "word":
        out["says"], out["lean"] = v["word"]["doc"], v["word"]["lean"]
        lines += (
            [["▪", f"A definition by {v['by'][v['full']]}", False]] if v["full"] in v["by"] else []
        )
        if v["full"] in last.get("uncertified", []):
            out["certified"] = [
                [
                    "Not certified. If this is a question that somebody should answer, read it and certify it",
                    True,
                ]
            ]
            lines.append(["!", *out["certified"][0]])
        lines += [
            ["", l, False]
            for l in ["In Lean:", *("  " + l for l in out["lean"].splitlines())]
            if out["lean"]
        ]
        lines += [["#", "Used by", False]] + [
            ["▪", chal.brief(n).removeprefix(p.name + "."), False]
            for n, c in [*claims.items(), *((c["name"], c) for c in last["challenges"])]
            if v["full"] in c.get("words", []) and n != v["full"]
        ]
        return (
            {**out, "state": "word"}
            if lines[-1][0] != "#"
            else {**out, "lines": lines[:-1], "state": "word"}
        )
    q = v["q"]
    out["says"] = (
        q["says"]
        if q
        else records[v["full"]]["doc"]
        if v["kind"] == "record"
        else claims[v["full"]]["doc"]
    )
    if q:
        a, c = asked[v["asked"]], kept.get(q["name"])
        lines.append(
            [
                "✓" if a[2] else "!",
                a[1]
                + (
                    f": {chal.certifier(c).removeprefix('certified by an AI, not a person: ').removeprefix('certified by ')}"
                    if c
                    else ""
                ),
                not a[2],
            ]
        )
        lines += [
            ["!" if (bad := l.startswith("! ")) else "", l.removeprefix("! "), bad]
            for l in chal.of(q)
        ]
        out["certified"] = [[t, doubt] for _, t, doubt in lines]
        if c and (x := c.get("explained")):
            lines.append(
                [
                    "",
                    f"Before that, {x['by']} put its Lean in plain words, which can be wrong: {' '.join(x['says'].split())}",
                    False,
                ]
            )

    def typed(n):
        """What an answer brought with it, and no record holds."""
        if ts := (q or {}).get("typed", {}).get(n):
            lines.append(["!", f"Typed into it, and in no record: {chal.some(ts)}", True])
            out["typed"] += ts

    if state:
        claim(v["full"], state, "") if not state[2] else lines.append(
            ["✓", f"{state[1]}: {says(v['full'])}", False]
        )
        typed(v["full"])
    if state and state[2] and (line := building(p, v["full"])):
        lines.append(["", line, False])
    for n, i in v.get("answers", []):
        lines.append([mark(told[i]), f"{told[i][1]}: {says(n)}", not told[i][2]])
        typed(n)
        if told[i][2] and (line := building(p, n)):
            lines.append(["", line, False])
    if v["kind"] == "challenge" and not v["answers"]:
        lines.append(["!", "No answer yet", True])
    if v["kind"] != "record":
        lines.append(["#", "Records it rests on" if v["rests"] else "It rests on no record", False])
    for r in v["rests"]:
        doc = records.get(r, {}).get("doc", "")
        bad = ids.get(r) in retracted
        fixed = r in after.get("corrected", [])
        lines.append(
            [
                "!" if bad or fixed else "▪",
                short(r)
                + (
                    (", no longer stands" if r in last.get("fallen", {}) else ", retracted")
                    if bad
                    else ", corrected"
                    if fixed
                    else ""
                ),
                bad or fixed,
            ]
        )
        out["rests"].append({"name": r, "says": lines[-1][1], "wrong": bad})
        if r in last.get("looked", {}):
            lines.append(["", last["looked"][r][0].upper() + last["looked"][r][1:], False])
        if r in last.get("gone", {}):
            lines.append(
                ["", f"Its source is gone: {last['gone'][r]}. The copy here is signed", False]
            )
        if doc and v["kind"] != "record":
            lines.append(["", doc, False])
        seen = records.get(r, {}).get("compared") if not fixed else ""
        lines.append(
            [
                "",
                f"Compared with its source: {seen}" if seen else "Not yet compared with its source",
                not seen,
            ]
        )
        out["rests"][-1]["compared"] = lines[-1][1:]
    uses = [
        n
        for n in dict.fromkeys(
            [
                *(q or {}).get("words", []),
                *claims.get(v["full"], {}).get("words", []),
                *(
                    "Organum." + n
                    for n in OTHERS.findall(claims.get(v["full"], {}).get("says", ""))
                ),
            ]
        )
        if n != v["full"]
    ]
    out["uses"] = [n for n in uses if n != out["question"]]
    out["falls"] = [
        f"{chal.brief(n).removeprefix(p.name + '.')}: {' '.join(about(n).split())}"
        for n, i in v["also"]
        if not told[i][2]
    ]
    if v["full"] in v["by"]:
        lines.append(["#", f"By {v['by'][v['full']]}", False])
    if by := trust.grouped(v["by"], uses):
        lines += [["#", "Definitions it uses", False], *(["▪", l, False] for l in by)]
    if v["also"]:
        lines.append(
            ["#", f"Also resting on {', '.join(r.rsplit('.', 1)[-1] for r in v['rests'])}", False]
        )
        for n, i in v["also"][:12]:
            claim(n, told[i], chal.brief(n).removeprefix(p.name + ".") + ": ")
        if len(v["also"]) > 12:
            lines.append(["", f"and {len(v['also']) - 12} more", False])
    return out


def building(p, name):
    """How something else uses an answer or a result that was kept."""
    m = re.fullmatch(rf"Organum\.{re.escape(p.name)}\.((Answers|Proved)\.(\w+)\..+)", name)
    return (
        m
        and (p.root / p.lean[0] / m[2] / f"{m[3]}.lean").is_file()
        and f"To build on it: `import {p.lean[0]}.{m[2]}.{m[3]}`, then `{m[1]}`"
    )


def text(v):
    head = f"{v['name']}\n  {' '.join(v['says'].split())}" if v["says"] else v["name"]
    return (
        head
        + "\n"
        + "\n".join(f"\n  {t}" if m == "#" else f"  {m or ' '} {t}" for m, t, _ in v["lines"])
    )


def named(answer):
    """The statements that an answer links to. Links inside code are left alone."""
    return list(dict.fromkeys(n for t in CODE.split(answer)[::2] for _, n in LINK.findall(t)))


def linked(p, answer):
    """An answer with its links checked. A statement that holds gets a check mark, one that doesn't says so, and a name that
    isn't there loses its link, so that writing a link can't make anything look proved."""
    parts, names = CODE.split(answer), named(answer)
    if not names:
        return {"text": answer, "links": {}}
    seen, links = dict(zip(names, views(p, names))), {}

    def one(m):
        v = seen[m[2]]
        if not v["found"]:
            return f"{m[1]} (✗ {v['words'].lower()}: `{m[2] or 'no name'}`)"
        sign = "✓" if v["holds"] else "" if v["kind"] != "claim" else f"✗ {v['words'].lower()}"
        to = f"{ADDRESS}{v['name']}?{len(links) + 1}"
        links[to] = {
            **v,
            "sentence": m[1],
        }  # Lean can't say that they mean the same, so a reader sees both
        return f"[{m[1]}{' ' + sign if sign else ''}]({to})"

    return {
        "text": "".join(LINK.sub(one, t) if i % 2 == 0 else t for i, t in enumerate(parts)),
        "links": links,
    }
