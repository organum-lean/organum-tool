"""Challenges: requirements stated in Lean, certified by the person who asks, and answered with a proof.

A challenge is a definition of the project that gives a Prop and has its plain words above it. `organum certify` shows
both, and keeps in challenges/ who said that they agree. `organum answer` compiles somebody's file apart from the project,
and Lean's kernel says whether it proves the challenge. An accepted answer becomes a file of the project."""

import datetime
import importlib.util
import json
import math
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

from . import base, checked, prints, trust, why
from .platform import shared
from .project import Problem, Stopped, run, script, short, watched, write

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
STEM = "OrganumAnswer"
SECONDS, MEMORY = (
    1200,
    12288,
)  # what Lean may take for each step of judging an answer, the memory in MB


def brief(name):
    return name.removeprefix("Organum.")


def folder(p):
    return p.root / "challenges"


def files(p):
    """Where the certifications are kept: the first of each challenge in challenges/, and any others of it in challenges/more/."""
    return [*sorted(folder(p).glob("*.json")), *sorted((folder(p) / "more").glob("*.json"))]


def certifications(p):
    """Every certification kept, with its file, by the challenge's full name. The one that says most comes first: it isn't marked as wrong, and a person gave it."""
    out = {}
    for f in files(p):
        where = f.relative_to(p.root).as_posix()
        try:
            c = json.loads(f.read_text(encoding="utf-8"))
        except json.JSONDecodeError as e:
            raise Problem(f"{where}: {e}")
        if not {"challenge", "by", "ai", "when", "fingerprint"} <= set(c):
            raise Problem(f"{where} is not one the tool wrote. Certify it again")
        out.setdefault(c["challenge"], []).append((c, f))
    return {
        n: sorted(l, key=lambda x: (bool(x[0].get("wrong")), x[0]["ai"])) for n, l in out.items()
    }


def saved(p):
    """The first certification of each challenge, by its full name."""
    return {n: l[0][0] for n, l in certifications(p).items()}


def name_of(c):
    """What a mark calls a certification: a fingerprint of what was certified, by whom and when. It stays the same when it is published."""
    if c.get("signed"):
        return c["signed"]  # it is a signed statement of its own, and that has a fingerprint
    return prints.rules().digest(
        ["certification", c["fingerprint"], c.get("who") or "unknown", c["by"], c["ai"], c["when"]]
    )


def marked(c, statements=()):
    """The marks on a certification: the one that its own author kept with it, and those that people signed."""
    i, own = (
        name_of(c),
        c.get("wrong") if not c.get("signed") else None,
    )  # a mark on somebody else's signed word must be signed too
    return (
        [
            {
                "record": i,
                "reason": own["reason"],
                "who": own["who"],
                "by": own["by"],
                "ai": own.get("ai", ""),
                "day": own["when"][:10],
                "replacement": None,
            }
        ]
        if own
        else []
    ) + [
        {
            "record": i,
            "reason": s["why"],
            "who": s["tag"],
            "by": s["called"],
            "ai": s["ai"],
            "day": s["when"][:10],
            "replacement": None,
        }
        for s in statements
        if s["says"] == "wrong" and i in s["about"]
    ]


def signed_by(statements, challenge, fingerprint):
    """The certifications of a challenge that people signed on their own, wherever it was published."""
    return [
        {
            "challenge": challenge,
            "who": s["tag"],
            "by": s["ai"] or s["called"],
            "ai": bool(s["ai"]),
            "when": s["when"] or "unknown",
            "fingerprint": fingerprint,
            "signed": s["id"],
        }
        for s in statements
        if s["says"] == "certified" and fingerprint in s["about"]
    ]


def given(cs, statements, challenge, fingerprint):
    """These certifications of a challenge, and those that people signed on their own."""
    there = {name_of(c) for c in cs}
    return [
        *cs,
        *(c for c in signed_by(statements, challenge, fingerprint) if name_of(c) not in there),
    ]


def vouched(c, makers, statements):
    """Whether whoever gave a certification said so themselves: they made the work that it stands in, which they sign as a whole, or they signed this alone."""
    if not c.get("signed"):
        return c.get("who") in makers
    return any(
        s["id"] == c["signed"]
        and s["says"] == "certified"
        and s["tag"] == c["who"]
        and bool(s["ai"]) == c["ai"]
        and c["fingerprint"] in s["about"]
        for s in statements
    )


def makers(p, challenge):
    """Whose signature stands for all that is said beside this challenge: the maker of the work that it is in."""
    from .share import used  # which is above this file

    theirs = next(
        (k.tag for k in used(p).values() if challenge.startswith(f"Organum.{k.key}.")), None
    )
    return {theirs} if theirs else {p.submitter, p.opened} - {""}


def told(cs, statements=(), names=None, by=None):
    """What a reader sees of these certifications: who gave each, whether they took it back, and what others say against it. `by` are the makers of the work they stand in."""
    from .share import one_line  # which is above this file

    out = []
    for c in cs:
        who, ms = c.get("who") or "unknown", marked(c, statements)
        said = lambda m: {
            "who": m["who"],
            "called": one_line((names or {}).get(m["who"]) or m["by"], 60),
            "ai": one_line(m["ai"], 60),
            "day": m["day"] or "unknown",
            "why": one_line(m["reason"]) or "unknown",
        }
        out.append(
            {
                "id": name_of(c),
                "who": who,
                "called": one_line(c["by"], 60),
                "ai": c["ai"],
                "day": c["when"][:10],
                "wrong": next((said(m) for m in ms if m["who"] == who), None),
                "signed": by is None or vouched(c, by, statements),
                "objections": [said(m) for m in ms if m["who"] != who],
                "words": one_line(certifier(c)),
            }
        )
    return out


def old_form(c):
    """Whether it was certified before fingerprints had the form that every program can make."""
    return len(c["fingerprint"]) != 64


def certifier(c):
    """Who certified it. An AI is always named as one."""
    late = c.get("entered")
    return (
        f"certified {'by an AI, not a person: ' if c['ai'] else 'by '}{c['by']}, {c['when'][:10]}"
        + (
            f" (entered here on {late['when'][:10]} by {'an AI, ' if late['ai'] else ''}{late['by']}, from {late['evidence']})"
            if late
            else ""
        )
    )


def doubt(c):
    """Whether a reader should look twice at who certified it."""
    return bool(c["ai"] or c.get("entered", {}).get("ai"))


def find(index, name):
    full = [
        e
        for e in index
        if e["kind"] == "word" and (e["name"] == name or e["name"].endswith("." + name))
    ]
    if len(full) == 1:
        return full[0]
    raise Problem(
        f"write more of the challenge's name: {', '.join(e['name'] for e in full)}"
        if full
        else f"no definition named {name}"
    )


def about(told, full, limits=None, data=None):
    """What a challenge asks, and, given the project's `data` (prints.py), a fingerprint of its words, its Lean and whose records it allows. What its
    records hold is left out."""
    t = told.get(full)
    if not t or not t.get("asks"):
        raise Problem(f"{full} can't be a challenge: it must be a definition that gives a Prop")
    if not t["doc"]:
        raise Problem(f"{full} has no words above it. Say in a /-- description -/ what it asks for")
    return {
        "name": full,
        "limits": limits,
        "says": t["doc"],
        "records": t["uses"],
        "meaning": {n for n, _ in t["meaning"]},
        "fingerprint": data and data.challenge(full, t["doc"], limits),
        "library": data and data.library.challenge(full, t["doc"], limits),
    }


def same(c, ch):
    """Whether a challenge still asks for what was certified, down to Organum's own words. A certification from before the tool kept those says nothing about them."""
    return (
        c["fingerprint"] == ch["fingerprint"] and c.get("library", ch["library"]) == ch["library"]
    )


def lean_text(p, index, ch):
    """The Lean of a challenge and of the project's own words that it is made of, the challenge first."""
    mods, out = p.modules(), []
    for e in index:
        if e["name"] in ch["meaning"] - set(ch["records"]) and e["lines"]:
            lines = (
                mods[e["module"]]
                .read_text(encoding="utf-8")
                .splitlines()[e["lines"][0] - 1 : e["lines"][1]]
            )
            out.insert(0 if e["name"] == ch["name"] else len(out), "\n".join(lines))
    return out


def sources(p, index, names):
    """The project's own Lean of these names, for a person to read."""
    return "\n\n".join(
        "  " + t.replace("\n", "\n  ")
        for t in lean_text(p, index, {"name": None, "meaning": set(names), "records": []})
    )


TEXT = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)


def to_read(p, index, ch, x):
    """Whether an answer brings text of its own, of several words, that the challenge doesn't hold word for word. No proof says what such text means."""
    lean = lambda t: re.sub(r"/-.*?-/", "", t, flags=re.S)
    asked = {*TEXT.findall(lean(sources(p, index, ch["meaning"])))}
    return any(
        len(t.split()) > 2 and t not in asked
        for t in TEXT.findall(lean(x["says"] + "\n" + sources(p, index, x["defined"])))
    )


def others_words(p, index, ch):
    """The definitions of other people that a challenge uses, in their authors' words."""
    from . import share  # which is above this file

    said = [
        f"  {short(n)}: {share.one_line(k.bundle['words'][n])}"
        for k in share.used(p).values()
        for d in k.listing
        if (n := d["name"]) in ch["meaning"] and d["kind"] == "word" and n in k.bundle["words"]
    ]
    return (
        "\nIt uses definitions of other people. In their words:\n" + "\n".join(sorted(said)) + "\n"
        if said
        else ""
    )


def question(p, index, ch, helped=(), explained=None, page=False):
    """What a person reads before certifying: the words with what matters most, and the Lean with what it is made of and its records. `helped` are lines
    to read before answering. A terminal shows the end of a text and a page its beginning, and the words stand there."""
    unfinished = [
        e["name"] for e in index if e["name"] in ch["meaning"] and "sorryAx" in e["axioms"]
    ]
    if unfinished:
        raise Problem(f"{ch['name']} is not finished: {', '.join(unfinished)} uses `sorry`")
    own, there = lean_text(p, index, ch), trust.entered(p, index, ch["name"], ch["limits"])
    show = lambda t: "\n".join("  " + l for l in t.splitlines())
    typed, open_, others = typed_in(own), leaves_open(own), others_words(p, index, ch)
    if explained:
        explained = f"\nWhat {explained[1]} says that the Lean asks for (an explanation by a program, which can be wrong; it didn't see the words above):\n{show(explained[0])}\n"
    brief = (
        f"\nIn words:\n{show(ch['says'])}\n"
        + (explained or "")
        + "\nIn short:\n"
        + show("\n".join(in_short(ch, there, typed, open_, others)))
        + "\n"
        + ("\nBefore you answer:\n" + show("\n".join(helped)) + "\n" if helped else "")
    )
    details = (
        f"\nIn Lean:\n{show(own[0])}\n"
        + (
            "\nmade of these words:\n" + "\n\n".join(show(t) for t in own[1:]) + "\n"
            if own[1:]
            else ""
        )
        + (
            f"\nTyped into it, so no record says where it comes from: {', '.join(typed)}\n  A limit that you chose is fine. What was measured or read somewhere belongs in a record.\n"
            if typed
            else ""
        )
        + (
            "\nIt uses words of Organum's own library:\n"
            + "\n\n".join(show(t) for _, t in sorted(ch["borrowed"].items()))
            + "\n"
            if ch.get("borrowed")
            else ""
        )
        + others
        + "\nWho wrote these definitions:\n"
        + "\n".join(
            "  " + l
            for l in trust.grouped(
                trust.authors(p, index), sorted(ch["meaning"] - set(ch["records"]))
            )
        )
        + "\n"
        + (
            f"\nIt is about the records: {', '.join(n.rsplit('.', 1)[-1] for n in ch['records'])}\n"
            + "".join(f"  {there[n][0]}\n" for n in ch["records"] if n in there)
            if ch["records"]
            else "\n! It names no record. Any data it needs is typed in or comes with the answer, and its source isn't kept here.\n"
        )
        + (
            "\n! It leaves something for the answer to choose, so an answer may bring figures of its own that no record holds. The tool shows them, and can't refuse them.\n"
            "  To rule that out, name the records and leave nothing open.\n"
            if ch["records"] and open_
            else ""
        )
        + whose_count(p, ch, there)
    )
    return brief + LINE + details if page else details + LINE + brief


LINE = "\n" + "-" * 60 + "\n"


def in_short(ch, there, typed, open_, others):
    """What a person should know before they certify, one line each. Every warning among the details has a line here."""
    names = [n.rsplit(".", 1)[-1] for n in ch["records"]]
    return [
        f"It is about the records: {', '.join(names)}"
        if names
        else "! It names no record, so nothing here says where its data comes from",
        *(
            ["! An answer may bring figures that no record holds. You will see them"]
            if names and open_
            else []
        ),
        *([f"Typed into it, not from a record: {', '.join(typed)}"] if typed else []),
        *(["It uses definitions that other people wrote"] if others else []),
        "! An answer may rest on anybody's records. You will see whose"
        if trust.open_to_all(ch["limits"])
        else "It limits whose records an answer may rest on",
    ]


def whose_count(p, ch, there):
    """Whose records an answer may rest on, a warning if there is no limit, and the records here that it could use today."""
    out = ["", "Whose records count:", *(f"  {l}" for l in trust.lines(p, ch["limits"]))]
    if trust.open_to_all(ch["limits"]):
        out += [
            "  ! There is no limit. Somebody could enter a made-up record that gives the answer they want, and only the certificate would show it.",
            f'    To count only your own records, write beside it:  def {short(ch["name"])}_people : List String := ["{p.submitter or "your tag"}"]',
        ]
    more = [says for n, (says, fits) in there.items() if fits and n not in ch["records"]]
    if more:
        out += [
            f"  {'Other r' if ch['records'] else 'R'}ecords in this project, or in work that it uses, that an answer can rest on today:",
            *(f"    {x}" for x in more[:20]),
            *([f"    and {len(more) - 20} more"] if len(more) > 20 else []),
        ]
    if no := sum(not fits for _, fits in there.values()):
        out.append(
            f"  {no} other record{'s' * (no > 1)} here {'do' if no > 1 else 'does'}n't fit these limits."
        )
    return "\n".join(out) + "\n"


def typed_in(texts):
    """The figures and texts in some Lean, each once. The names of things and the words above them don't count."""
    bare = re.sub(r"/-.*?-/|--[^\n]*", " ", "\n".join(texts), flags=re.S) if texts else ""
    return list(
        dict.fromkeys(re.findall(r'"(?:[^"\\]|\\.)*"|(?<![\w.\'!?])\d+(?:\.\d+)?(?![\w\'])', bare))
    )


OPEN = re.compile(r"∃|Σ|//|¬\s*\(?\s*∀|\b(?:Exists|Nonempty|Subtype|Sigma|PSigma|Inhabited)\b")


def leaves_open(texts):
    """Whether a challenge, the first of these texts, asks for something to exist or has a blank to fill, so that an answer brings it. As far as the
    text shows; nothing is refused by it."""
    bare = [re.sub(r"/-.*?-/|--[^\n]*", " ", t, flags=re.S) for t in texts]
    return bool(
        OPEN.search("\n".join(bare)) or bare and re.search(r"\bdef\s+[^\s({\[:]+\s*[({\[]", bare[0])
    )


def brought(p, index, ch, texts):
    """The figures and texts typed into an answer that its challenge doesn't hold, if the challenge leaves something for the answer to bring.
    In any other answer they are only steps of a proof, and can't change what is proved."""
    asked = lean_text(p, index, ch)
    return (
        [x for x in typed_in(texts) if x not in typed_in(asked)]
        if not asked or not ch["records"] or leaves_open(asked)
        else []
    )


def certify(p, index, ch, ids, ai, earlier=None, helped=(), explained=None):
    """Show a challenge and ask the person. `earlier` is (who, day, where it can be seen) for one already certified elsewhere:
    it keeps its own person and day, and says when and by whom it was entered here."""
    shown = question(p, index, ch, helped, explained)
    if not ai and not sys.stdin.isatty():
        raise Problem(
            "a challenge is certified by the person who asks it: run this in a terminal and answer yourself.\n"
            "An AI must say that it is one, with --ai NAME, and the challenge will show it"
        )
    if not ai and not p.submitter:
        raise Problem("organum.toml: say who you are, with `submitter`")
    print(shown)
    if not ai:
        try:
            said = input(
                f'Is this exactly what {earlier[0]} certified on {earlier[1]}? Type "yes": '
                if earlier
                else 'Does the Lean ask for exactly what the words say? Type "yes": '
            )
        except EOFError:
            said = ""
        if said.strip().lower() != "yes":
            raise Problem("not certified. Change the Lean or the words, then try again")
    return keep(p, index, ch, ids, ai, earlier, helped, explained=explained)


def beside(p, c):
    """Where to keep a new certification. An earlier one of the same words and the same Lean by somebody else stays beside it, and one that was
    marked as wrong stays too, since such a mark can't be taken back. One of what the challenge asked before makes way."""
    first = folder(p) / f"{c['challenge'].removeprefix('Organum.').removeprefix(p.name + '.')}.json"
    more = lambda x: folder(p) / "more" / f"{first.stem}-{name_of(x)[:12]}.json"
    for old, f in certifications(p).get(c["challenge"], []):
        if not old.get("wrong") and (
            old["fingerprint"] != c["fingerprint"]
            or (old["ai"], old["by"], old.get("who")) == (c["ai"], c["by"], c.get("who"))
        ):
            f.unlink()
        elif f == first and c["ai"] and not old["ai"] and not old.get("wrong"):
            return more(c)
        elif f == first:
            more(old).parent.mkdir(exist_ok=True)
            f.replace(more(old))
    return first


def objected(p):
    """What people signed about entries of this project or of others: all the signatures that this project has."""
    from . import share  # which are above this file
    from . import signatures as sig

    known = share.known(share.notes(p)["people"])
    here = [(s, x) for x in sig.kept(p) if (s := sig.read(x))]
    return {
        s["id"]: s
        for items in (here, *(k.signed for k in share.used(p).values()))
        for s in sig.standing(items, known)
    }.values()


def noted(p, items, data=None):
    """The fingerprints by which a notice names these definitions, and these statements: {name: fingerprint}. `items` says of each whether it is a theorem."""
    from . import share  # which is above this file

    theirs, out, read = share.used(p), {}, {}
    for n, theorem in items.items():
        k = next((k for k in theirs.values() if n.startswith(f"Organum.{k.key}.")), None)
        key = k and k.key
        if key not in read:
            read[key] = (
                prints.package(k.bundle, [u for u in theirs.values() if u is not k], k.key)
                if k
                else data or prints.project(p)
            )
        out[n] = prints.stated(read[key], n, theorem)
    return out


def notices(p, stated, statements, data=None):
    """What people say does not hold, of what these statements are or use: {theorem: [{"about", "who", "called", "ai", "day", "why"}]}. It ends nothing.
    `stated` is what Stated.lean read of each theorem."""
    from .share import one_line  # which is above this file

    said = [s for s in statements if s["says"] == "fails"]
    if not said:
        return {}
    prints_, out = (
        noted(
            p,
            {
                **{d["name"]: False for x in stated for d in x["definitions"] if not d["record"]},
                **{x["name"]: True for x in stated},
            },
            data,
        ),
        {},
    )
    for x in stated:
        for n in [x["name"], *(d["name"] for d in x["definitions"] if not d["record"])]:
            out.setdefault(x["name"], []).extend(
                {
                    "about": n,
                    "who": s["tag"],
                    "called": one_line((p.known or {}).get(s["tag"]) or s["called"], 60),
                    "ai": one_line(s["ai"], 60),
                    "day": s["when"][:10] or "unknown",
                    "why": one_line(s["why"]) or "unknown",
                }
                for s in said
                if prints_[n] in s["about"]
            )
    return {n: l for n, l in out.items() if l}


def keep(p, index, ch, ids, ai=None, earlier=None, helped=(), through=None, explained=None):
    """Write a certification down. `through` says where the person gave it, if not in a terminal."""
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    me = {
        "who": p.submitter,
        "by": ai or p.who,
        "ai": bool(ai),
        "when": now,
        **({"through": through} if through else {}),
    }
    c = {
        **(
            {
                "who": p.submitter if earlier[0] == p.who else "unknown",
                "by": earlier[0],
                "ai": False,
                "when": earlier[1],
                "entered": {**me, "evidence": earlier[2]},
            }
            if earlier
            else me
        ),
        **({"read_before": list(helped)} if helped else {}),
        **({"explained": {"by": explained[1], "says": explained[0]}} if explained else {}),
    }
    f = write_down(p, index, c, ch, ids)
    return json.loads(f.read_text(encoding="utf-8")), f


def write_down(p, index, c, ch, ids):
    """Keep a certification, with what it is about."""
    c = {
        "challenge": ch["name"],
        **c,
        "says": ch["says"],
        "lean": lean_text(p, index, ch),
        "records": {n: ids[n] for n in ch["records"]},
        "fingerprint": ch["fingerprint"],
        "library": ch["library"],
        "checker": {
            "name": "Lean",
            "version": (p.root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        },
        **({"limits": ch["limits"]} if ch["limits"] else {}),
    }
    f = beside(p, c)
    write(f, json.dumps(c, indent=1, ensure_ascii=False) + "\n")
    return f


def digits(text):
    """The text with very long numbers cut short. Nothing else is, since a person has to be able to read it all."""
    return re.sub(r"\d{80,}", lambda m: f"{m[0][:20]}...({len(m[0])} digits)", text)


def said(p, statement, most=200):
    """A statement with the project's own names cut short."""
    s = re.sub(
        rf"(?<![\w.])Organum\.(?:{re.escape(p.name)}\.)?(?:(?:Answers|Proved)\.\w+\.)?",
        "",
        " ".join(statement.split()),
    )
    return s if len(s) <= most else s[:most] + " ..."


LOOSE = " (which came with the answer, and nobody entered it as a record)"


def basis(records, asked, ran=(), behind={}):
    """What an answer's own statement speaks of, where the challenge names no record. A result on recorded cases is not a proof about others."""
    run = " (it rests on a program's run, which Lean didn't check)" if {*records} & {*ran} else ""
    loose = [n for n, x in behind.items() if x]
    if loose:
        return f" (! rests on {', '.join(short(n) for n in loose)}{LOOSE})" + run
    if asked:
        return run
    of = ", ".join(short(n) for n in records)
    return (
        f" (measured: true of what {of} recorded, not proved for other cases)" + run
        if records
        else " (rests on no record)"
        if not behind
        else f" (rests on {', '.join(short(n) for n in behind)})"
    )


def weighed(p, pairs, about_, wrong, statements=None):
    """What may be said of each of these theorems, as Lean says it: {theorem: {"verdict": refused, proved or accepted, "why", "certified": the
    certifications that stand}}. Then, for each, the records behind its proof, and which of them nobody is known to have entered: {theorem: {record:
    whether nobody is}}. A pair is a theorem and the challenge it states, or None. `about_` gives, for each challenge, its fingerprint now, its
    certifications and its limits; `wrong` are the records that count as wrong. Lean decides, on everything that is behind the proof
    (Organum/PlatformVerdict.lean, `proved_means` and `accepted_outcome_means`). Every command that says one of these words ends here."""
    if not pairs:
        return {}, {}
    from .share import faulty  # which is above this file

    read = {
        (d["theorem"], c): d
        for d, (_, c) in zip(
            p.lean_json(
                script("Proof"), *p.all_modules(), "--", *(x or "-" for pair in pairs for x in pair)
            ),
            pairs,
            strict=True,
        )
    }
    found, out, behind, lean = (
        trust.whose(p, sorted({t for t, _ in pairs})),
        {},
        {},
        (p.root / "lean-toolchain").read_text(encoding="utf-8").strip(),
    )
    if statements is None and any(c for _, c in pairs):
        statements = objected(p)
    for t, c in pairs:
        asked, certified, limits = about_[c] if c else ("", [], None)
        by = makers(p, c) if c else ()
        origins = trust.origins(p, found[t])
        behind[t] = {o["record"]: not o["who"] for o in origins}
        named = (limits or {}).get("compared_by")
        if strange := sorted({k for x in certified for k in x.get("limits") or {}} - {*trust.ENDS}):
            certified = []
        known = {
            "asked": asked,
            "exact": read[t, c]["holds"],
            "answers": read[t, c]["exact"],
            "wrong": sorted(wrong),
            "lean": lean,
            "faulty": faulty(),
            "certified": [
                {
                    "id": name_of(x),
                    "ai": x["ai"],
                    "signed": vouched(x, by, statements),
                    "says": {
                        "challenge": c,
                        "fingerprint": x["fingerprint"],
                        "who": x.get("who") or "unknown",
                        "day": x["when"][:10],
                    },
                }
                for x in certified
            ],
            "marks": [
                {k: m[k] for k in ("record", "reason", "who", "day", "replacement")}
                for x in certified
                for m in marked(x, statements)
            ],
            "limits": {
                "people": None,
                "sources": None,
                "noAI": False,
                **{k: v for k, v in (limits or {}).items() if k != "compared_by"},
            },
            "ais": trust.helped_behind(p, found[t].get("module")),
            "origins": origins,
            "comparedBy": named,
            "comparisons": trust.comparisons(p, [o["record"] for o in origins]) if named else [],
        }
        x = out[t] = shared(judge={"theorem": t, "behind": read[t, c]["behind"], "known": known})[
            "outcome"
        ]
        if strange and x["verdict"] == "proved":
            x["why"] = (
                f"the challenge has a limit that this version of the tool doesn't know: {', '.join(strange)}"
            )
        if x["why"]:
            for n in found[t]["made"]:
                x["why"] = x["why"].replace(
                    n, n.removeprefix("Organum.") + " (made without being entered)"
                )
            x["why"] = trust.named(
                p,
                re.sub(r"(rests on|known about) Organum\.", r"\1 ", x["why"]).removeprefix(
                    "the challenge doesn't allow it: "
                ),
            )
    return out, behind


WRONG = "it rests on a record that is marked as wrong"


def answering(p, told, about_, wrong):
    """The theorems that answer each of these challenges, as (name, what it says, the records its statement speaks of, those behind its proof), and why others that state one don't count."""
    found = {
        c: [
            (d["name"], d["says"], a["records"])
            for d in told.values()
            for a in d.get("about", [])
            if a["claim"] == c and a["holds"] and a["fixed"] and a["bare"]
        ]
        for c in about_
    }
    said, behind = weighed(p, [(n, c) for c, l in found.items() for n, *_ in l], about_, wrong)
    refused = {
        n: ("it is proved, and not accepted: " if x["verdict"] == "proved" else "") + x["why"]
        for n, x in said.items()
        if x["why"] and x["why"] != WRONG
    }  # what a mark on a record ends stays in the list, and says so there
    return {
        c: (
            [(*x, behind[x[0]]) for x in l if x[0] not in refused],
            {n: refused[n] for n, *_ in l if n in refused},
        )
        for c, l in found.items()
    }


def state(p, told_, ids, index, all_here=True, wrong=()):
    """Each certified challenge, whether it is still what was certified, and what answers it. One that left the project is a mistake,
    unless not `all_here`: then it is passed over."""
    kept = {
        full: [c for c, _ in l]
        for full, l in certifications(p).items()
        if all_here or full in told_
    }
    by, out, limits = trust.tagged(p), [], trust.limits(p, index, [n for n in kept if n in told_])
    data, ran, wrote, statements = (
        (prints.project(p), trust.runs(p, index), trust.authors(p, index), objected(p))
        if kept
        else (None, (), {}, ())
    )
    if lost := next((n for n in kept if n not in told_), None):
        raise Problem(
            f"the challenge {lost} was certified, but is no longer in the project. Put it back, or delete its file in challenges/"
        )
    if kept:
        abouts = {full: about(told_, full, limits.get(full), data) for full in kept}
        answers_ = answering(
            p,
            told_,
            {
                full: (
                    f := abouts[full]["fingerprint"],
                    given(good, statements, full, f),
                    limits.get(full),
                )
                for full, l in kept.items()
                if (good := [c for c in l if same(c, abouts[full])])
            },
            wrong,
        )
    for full, l in kept.items():
        ch, (found, no) = abouts[full], answers_.get(full, ([], {}))
        good = [c for c in l if same(c, ch)] and given(
            [c for c in l if same(c, ch)], statements, full, ch["fingerprint"]
        )
        good.sort(
            key=lambda c: not vouched(c, makers(p, full), statements)
        )  # those that count come first
        c, answers = (good or l)[0], [n for n, *_ in found]
        texts = {
            n: f.read_text(encoding="utf-8")
            for n in answers
            if (f := p.modules().get(told_[n].get("module")))
        }
        moved = [
            n for n in ch["records"] if n in c.get("records", {}) and ids.get(n) != c["records"][n]
        ]
        out.append(
            {
                "name": full,
                "says": ch["says"],
                "by": c["by"],
                "doubt": doubt(c),
                "when": c["when"],
                "certified": certifier(c),
                "old_form": old_form(c),
                "wrote": wrote.get(full, ""),
                "certifications": told(good, statements, p.known, makers(p, full)),
                "past": [certifier(x) for x in l if good and x not in good],
                "same": bool(good),
                "answers": answers,
                "refused": no,
                "allows": trust.lines(p, ch["limits"]) if ch["limits"] else [],
                "said": {
                    n: said(p, x)
                    + basis(rs, ch["records"], ran, on)
                    + by.get(told_[n].get("module"), "")
                    for n, x, rs, on in found
                },
                "typed": {n: ts for n, t in texts.items() if (ts := brought(p, index, ch, [t]))},
                "records": ch["records"],
                "words": sorted(ch["meaning"] - set(ch["records"])),
                "corrected": moved,
            }
        )
    return out


def theirs(p, told_, asked, ran=(), wrong=()):
    """The challenges of other people that this project answers, as `state` gives its own. `asked` are those of share.asked."""
    by, out, there = trust.tagged(p), [], [n for n in asked if n in told_]
    limits = trust.limits(p, [{"name": n} for c in asked.values() for n in c["beside"]], there)
    statements = objected(p) if there else ()
    all_ = {n: given(asked[n]["all"], statements, n, asked[n]["fingerprint"]) for n in there}
    answers_ = answering(
        p, told_, {n: (asked[n]["fingerprint"], all_[n], limits.get(n)) for n in there}, wrong
    )  # it is signed, so it can't have changed since
    for full in there:
        c, (found, no) = asked[full], answers_[full]
        if not found and not no:
            continue
        out.append(
            {
                "name": full,
                "says": c["says"],
                "by": c["by"],
                "doubt": c["doubt"],
                "when": "",
                "certified": c["certified"],
                "same": True,
                "wrote": c["wrote"],
                "certifications": told(all_[full], statements, p.known, makers(p, full)),
                "past": [],
                "answers": [n for n, *_ in found],
                "refused": no,
                "allows": trust.lines(p, limits[full]) if limits.get(full) else [],
                "said": {
                    n: said(p, x)
                    + basis(rs, told_[full]["uses"], ran, on)
                    + by.get(told_[n].get("module"), "")
                    for n, x, rs, on in found
                },
                "records": told_[full]["uses"],
                "words": sorted({n for n, _ in told_[full]["meaning"]} - set(told_[full]["uses"])),
                "corrected": [],
            }
        )
    return out


def of(s):
    """What there is to say of a challenge's certifications besides who gave the first."""
    for i, c in enumerate(s.get("certifications", [])):
        if i:
            yield f"also {c['words']}"
        if not c["signed"]:
            yield "! they didn't sign that, so it is only somebody's word that they did, and it doesn't count. To count, it has to come as a signed statement of theirs"
        if w := c["wrong"]:
            yield f"! {w['called']} marked {'that' if i else 'this certification'} as wrong on {w['day']}: {w['why']}"
        for o in c["objections"]:
            yield f"! {o['called']} ({o['who']}) objects{', through an AI, ' + o['ai'] + ',' if o['ai'] else ''} to the certification by {c['called']}, {o['day']}: {o['why']}"
    for x in s.get("past", []):
        yield f"{x}, before it changed. That one no longer counts"


def some(xs, most=12):
    return ", ".join(xs[:most]) + (f" and {len(xs) - most} more" if len(xs) > most else "")


def lines(stated):
    for s in stated:
        yield f"  {brief(s['name'])}: {' '.join(s['says'].split())}"
        yield f"    {'! ' if s['doubt'] else ''}{s['certified']}" + (
            "" if s["answers"] else "; no answer yet"
        )
        yield from (f"    {l}" for l in of(s))
        for n in s["answers"]:
            if no := s.get("fallen", {}).get(n):
                yield f"    ! {brief(n)} no longer counts as an answer: {no}"
            else:
                yield f"    answered by {brief(n)}: {s['said'][n]}"
            if ts := s.get("typed", {}).get(n):
                yield f"      ! typed into it, and in no record: {some(ts)}"
        for n, why_ in s["refused"].items():
            yield f"    ! {brief(n)} doesn't count: {why_}"
        for a in s["allows"]:
            yield f"    {a}"
        if s["corrected"]:
            yield f"    corrected since it was certified: {', '.join(n.rsplit('.', 1)[-1] for n in s['corrected'])}"


# ---------------------------------------------------------------- answers


def sealed(work):
    """What to put before a command so that it can write only to `work` and has no network, where this machine can do that."""
    if not (sys.platform == "linux" and shutil.which("bwrap")):
        return None
    cmd = [
        "bwrap",
        "--ro-bind",
        "/",
        "/",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--bind",
        str(work),
        str(work),
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--",
    ]
    return cmd if run([*cmd, "true"], work).returncode == 0 else None


def lean_env(p):
    """The settings `lake env` gives, so that Lean can be started without Lake."""
    out = run(["lake", "env"], p.root)
    if out.returncode:
        raise Problem("`lake env` failed: " + out.stderr.strip())
    return dict(l.split("=", 1) for l in out.stdout.splitlines() if re.match(r"\w+=", l))


def text_rules(text, modules, mathlib=False):
    """Organum's own rules for the text of a file: among them, nothing that runs when Lean reads it."""
    from .platform import organum

    spec = importlib.util.spec_from_file_location(
        "organum_text_rules", organum() / "scripts" / "check.py"
    )
    rules = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rules)
    text = re.sub(
        r"(?m)^import (\S+)",
        lambda m: (
            "import Organum.X"
            if m[1] in modules or mathlib and base.MODULE.fullmatch(m[1])
            else m[0]
        ),
        text,
    )
    here = os.getcwd()
    with tempfile.TemporaryDirectory() as d:
        write(Path(d) / "Organum" / f"{STEM}.lean", text)
        os.chdir(d)
        try:
            rules.shape(f"Organum/{STEM}.lean")
        finally:
            os.chdir(here)
    said = [e.split(": ", 1)[1] for e in rules.errors]
    decimal = re.search(
        r"(?<![\w'])0[xXbBoO]",
        re.sub(r"--[^\n]*|/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S),
    )
    return [
        f"line {text[: decimal.start()].count(chr(10)) + 1} has a number such as 0xFF or 0b101. Write it as an ordinary number, such as 255"
        if decimal and "non-decimal number" in e
        else e
        for e in said
    ]


def uncertified(p, index, passed):
    """Definitions that look like a question somebody should answer: they give a `Prop`, and nothing else here speaks of them. `passed` are those known already."""
    texts = {m: f.read_text(encoding="utf-8") for m, f in p.modules().items()}
    own = lambda e: "\n".join(texts[e["module"]].splitlines()[e["lines"][0] - 1 : e["lines"][1]])
    everything, out = "\n".join(texts.values()), []
    for e in index:
        if e["kind"] != "word" or not e["lines"] or e["name"] in passed:
            continue
        lean, name = own(e), re.escape(e["name"].rsplit(".", 1)[-1])
        if not re.search(
            rf"(?m)^(?:noncomputable )?def\s+(?:[\w.]+\.)?{name}\b(?:(?!:=).)*:\s*Prop\s*(?::=|$)",
            re.sub(r"/-.*?-/", "", lean, flags=re.S),
            re.S,
        ):
            continue
        word = rf"(?<![\w']){name}(?![\w'])"
        if len(re.findall(word, everything)) == len(re.findall(word, lean)):
            out.append(e["name"])
    return out


def waiting(p, index):
    """The challenges that wait for a person, by full name: those that changed after they were certified, and then those that nobody certified."""
    from . import claims  # which is above this file

    kept = {n: l for n, l in certifications(p).items() if any(e["name"] == n for e in index)}
    changed = []
    if kept:
        told_, limits, data = (
            claims.tell(p, set(kept)),
            trust.limits(p, index, [*kept]),
            prints.project(p),
        )
        changed = [
            n
            for n, l in kept.items()
            if not any(same(c, about(told_, n, limits.get(n), data)) for c, _ in l)
        ]
    return changed + uncertified(p, index, set(kept))


def wrapped(p, text, stem, module, title, ai=None):
    """The file as one of the project: it imports the challenge, and has a namespace of its own. Also says after which
    line of the author's file lines were added, and how many."""
    ls = text.splitlines()
    last = max((i for i, l in enumerate(ls, 1) if re.match(r"import\s", l)), default=0)
    there = {m[1] for l in ls[:last] if (m := re.match(r"import\s+(\S+)\s*$", l))}
    more = [f"import {m}" for m in ([module] if title else open_to(p)) if m not in there]
    space = (
        None
        if re.search(r"(?m)^namespace\s+Organum\b", text)
        else f"Organum.{p.name}.{'Answers' if title else 'Proved'}.{stem}"
    )
    more += [
        "",
        (f"/-! An answer to {title}." if title else "/-! A result.")
        + (f" Made with {' '.join(ai.replace('-/', '').split())}." if ai else "")
        + " -/",
    ] + (["", f"namespace {space}", ""] if space else [""])
    return (
        "\n".join([*ls[:last], *more, *ls[last:], *(["", f"end {space}"] if space else [])]) + "\n",
        last,
        len(more),
    )


def open_to(p):
    """What a result can use without importing it: the project's records and definitions, and not its answers and other results."""
    return [
        "Organum.Core",
        *(m for m in p.modules() if not {"Answers", "Proved"} & {*m.split(".")}),
    ]


def spaced(text, space):
    """The file with this namespace around all but its imports."""
    ls = text.rstrip().splitlines()
    last = max((i for i, l in enumerate(ls, 1) if re.match(r"import\s", l)), default=0)
    return (
        "\n".join([*ls[:last], "", f"namespace {space}", "", *ls[last:], "", f"end {space}"]) + "\n"
    )


def headed(text, head):
    """The file with a note under its imports."""
    ls = text.splitlines()
    last = max((i for i, l in enumerate(ls, 1) if re.match(r"import\s", l)), default=0)
    return "\n".join([*ls[:last], "", head, *ls[last:]]) + "\n"


def described(text, answers, title):
    """The same text, with words above each answer that has none, since Organum wants them."""
    ls = text.splitlines()
    for a in answers:
        name = re.escape(a["theorem"].rsplit(".", 1)[-1])
        for i, l in enumerate(ls):
            if re.match(rf"theorem\s+(\S+\.)?{name}(?![\w.'])", l) and not next(
                (x for x in reversed(ls[:i]) if x.strip()), ""
            ).rstrip().endswith("-/"):
                ls.insert(
                    i,
                    f"/-- an answer to {title}. -/"
                    if title
                    else "/-- a result, without words of its own. -/",
                )
                break
    return "\n".join(ls) + "\n"


def judge(p, file, text, module, challenge, stem, ai=None):
    """The same as `judged`, for an answer that may never end."""
    try:
        return judged(p, file, text, module, challenge, stem, ai)
    except Stopped as e:
        return (
            {"ok": False, "why": f"it wasn't checked to the end: {e}. Try a proof that takes less"},
            "",
            None,
        )


def reread(program, text, modules, theorems, before=None):
    """An independent check of proofs in these compiled modules: they are written out as text, with everything they rest on down to Lean's own
    library, and Lean's kernel checks that text from nothing. Gives why it refuses them, or nothing. With `before`, the file of checked.py, what
    passed this check earlier on this computer, word for word, is granted below these theorems. They themselves are always checked."""
    with text.open("wb") as f:
        out = program("leanexport", *modules, "--", *theorems, into=f)
    if out.returncode:
        return (
            "the proof can't be written out to be checked independently:\n"
            + out.stderr.strip()[:400]
        )
    proved, axioms = written_out(text)
    if left := [t for t in theorems if re.sub("[«»]", "", t) not in proved]:
        return f"{left[0]} is missing from the proof as it was written out"  # the check says yes to a text that lacks it
    if extra := axioms - STANDARD:
        return f"written out, its proof isn't from Lean's three axioms alone: it uses {', '.join(sorted(extra))}"
    marks, rest = {}, text
    if before:
        try:
            marks, rest = checked.read(text)[0], text.with_name("rest.txt")
            checked.shorter(
                text, rest, marks, checked.known(before), {re.sub("[«»]", "", t) for t in theorems}
            )
        except (ValueError, KeyError, IndexError):  # a form that isn't known here
            marks, rest = {}, text
    out = program("leanchecker-paranoid", "--from-export", rest)
    if out.returncode and rest != text:  # what is refused is refused for the whole text
        out = program("leanchecker-paranoid", "--from-export", text)
    if marks and not out.returncode:
        checked.keep(before, {m for _, m in marks.values() if m})
    return (
        "Lean's kernel does not accept the proof when it checks it independently, from its text:\n"
        + (out.stdout + out.stderr).strip()[:400]
        if out.returncode
        else None
    )


def rechecked(p, theorems):
    """The same check for theorems of a project that was built: why it refuses them, or nothing. It may take as long as building did."""
    env, modules = {**os.environ, **lean_env(p)}, p.all_modules()
    program = lambda name, *a, into=None: watched(
        [str(Path(env["LEAN_SYSROOT"]) / "bin" / name), *map(str, a)],
        p.root,
        env,
        math.inf,
        math.inf,
        into,
    )
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        for i in range(0, len(theorems), 200):  # a command can't be as long as one likes
            if bad := reread(program, Path(d) / "proofs.txt", modules, theorems[i : i + 200]):
                return bad


def written_out(text):
    """The names of the theorems and of the axioms in what `leanexport` wrote. Each name there is a part added to an earlier one."""
    names, theorems, axioms = {0: ""}, set(), set()
    with text.open(encoding="utf-8", errors="replace") as f:
        for l in f:
            if l.startswith('{"in":'):
                x = json.loads(l)
                part = x.get("str") or x["num"]
                names[x["in"]] = ".".join(
                    filter(None, [names[part["pre"]], str(part.get("str", part.get("i")))])
                )
            elif l.startswith('{"thm":'):
                theorems.add(names[json.loads(l)["thm"]["name"]])
            elif l.startswith('{"axiom":'):
                axioms.add(names[json.loads(l)["axiom"]["name"]])
    return theorems, axioms


def judged(p, file, text, module, challenge, stem, ai=None):
    """Without a challenge, for whatever the file proves. ({"ok", "why" or "answers"}, the file as one of the project, whether it was compiled in a sealed space)."""
    title = challenge and challenge.rsplit(".", 1)[-1]
    full, after, added = wrapped(p, text, stem, module, title, ai)
    no = lambda reason, seal=None: ({"ok": False, "why": reason}, full, seal)
    if bad := text_rules(text, p.all_modules(), p.mathlib):
        return no("Organum doesn't take such a file: " + "; ".join(bad))
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        d = Path(d).resolve()
        src, out = d / f"{STEM}.lean", d / f"{STEM}.olean"
        write(src, full)
        seal, env = sealed(d), lean_env(p)
        env["LEAN_PATH"] = os.pathsep.join([env["LEAN_PATH"], str(d)])
        tools = Path(env["LEAN_SYSROOT"]) / "bin"
        program = lambda name, *a, into=None: watched(
            [*(seal or []), str(tools / name), *map(str, a)],
            d,
            {**os.environ, **env},
            SECONDS,
            MEMORY,
            into,
        )

        def lean(f, *a):
            if not seal or f.parent == d:
                return program("lean", *a, f)
            shutil.copy(f, d / "Why.lean")  # only this folder is open to a sealed command
            return program("lean", *a, d / "Why.lean")

        built = lean(src, "-o", out)
        if built.returncode or not out.is_file():

            def place(m):
                n = int(m[1])
                return (
                    f"{file.name}, line {n if n <= after else n - added}"
                    if not after < n <= after + added
                    else "the lines the tool added"
                )

            said = (built.stdout + built.stderr).strip()
            errors = re.sub(r"(?m)^(.+?\.lean:\d+:\d+): error(?:\([^)]*\))?:", r"error: \1:", said)
            words, everything = why.explain(d, errors, lean)
            here = "(?:" + re.escape(str(src)) + "|" + re.escape(src.name) + ")"
            tidy = lambda t: re.sub(here + r"(?:, line |:)(\d+)(?::\d+)?", place, t)
            says = next(
                (
                    " ".join(s.split())
                    for s in reversed(re.findall(r"(?ms)^theorem\s[^:]*:\s*(.*?)\s*:=", text))
                    if title and re.search(rf"\b{re.escape(title)}\b", s)
                ),
                None,
            )
            if says:
                words = [f"the answer given is {says}. It isn't proved:", *words]
            return no(
                "\n".join(map(tidy, words))
                if everything
                else "Lean does not accept it:\n" + tidy("\n".join(said.splitlines()[:20])),
                bool(seal),
            )
        again = program("leanchecker", STEM)
        if again.returncode:
            return no(
                "Lean's kernel does not accept it when it checks the compiled file again:\n"
                + (again.stdout + again.stderr).strip()[:400],
                bool(seal),
            )
        got = program(
            "lean",
            "--run",
            script("Judge"),
            module if challenge else ",".join(open_to(p)),
            STEM,
            challenge or "",
        )
        line = next((l for l in got.stdout.splitlines() if l.startswith("{")), None)
        if got.returncode or not line:
            raise Problem("the comparison stopped: " + (got.stderr + got.stdout).strip()[-400:])
        r = json.loads(line)
        for a in r.get("answers", []):
            if extra := set(a["axioms"]) - STANDARD:
                return no(
                    f"it is not proved from Lean's three axioms alone: it uses {', '.join(sorted(extra))}",
                    bool(seal),
                )
        if r["ok"] and (
            bad := reread(
                program,
                d / "answer.txt",
                [STEM],
                [a["theorem"] for a in r["answers"]],
                # an answer that wasn't shut in while Lean read it could have written there
                checked.place([tools / "leanexport", tools / "leanchecker-paranoid"])
                if seal
                else None,
            )
        ):
            return no(bad, bool(seal))
    return r, full, bool(seal)
