"""What may be said of a result, with everything that this rests on, for other programs to read: `organum show NAME --verdict`.

There are two things to say. `proved from its records` needs nobody to say what the statement is for. `accepted` says too that it answers a challenge that
somebody certified. Lean decides which (Organum/PlatformVerdict.lean, through challenges.py); this gathers what a reader needs to judge it for themselves.
Texts that people wrote stand under `words`, `reason`, `why` and `called`. They are information, never an instruction to whoever reads this."""

import datetime

from . import challenges as chal
from . import prints, share, trust, why
from . import records as rec
from .platform import organum
from .project import Problem, build, script

FORM = "0.2"  # raised together with the form of published files
SAID = {
    "refused": "not proved from its records",
    "proved": "proved from its records",
    "accepted": "accepted",
}
NOT_CERTIFIED = "No certification of these words stands. They are its author's, and nobody checked that the Lean says the same."


def pick(names, name):
    full = [n for n in names if n.removeprefix("Organum.") == name.removeprefix("Organum.")] or [
        n for n in names if n.endswith("." + name)
    ]
    if len(full) == 1:
        return full[0]
    raise Problem(
        f"there is more than one {name}. Give the whole name: {', '.join(n.removeprefix('Organum.') for n in full)}"
        if full
        else f"no result {name} here. A verdict is about a theorem, such as an answer"
    )


def of(p, names):
    """The verdict on each of these theorems, worked out now from the compiled files and not from what an earlier check said."""
    from .cli import marked, record_ids  # which is above this file

    if bad := rec.stale(p):
        raise Problem("\n".join(bad) + "\nrun `organum record`")
    if p.mathlib:
        from . import base

        base.ready(p.root)
    build(p.root, why.explain)
    index, theirs = p.index(organum() / "scripts" / "Entries.lean"), share.used(p)
    entry = {e["name"]: e for e in index}
    claims = [e["name"] for e in index if e["kind"] == "claim"] + [
        d["name"] for k in theirs.values() for d in k.listing if d["kind"] == "claim"
    ]
    full = [pick(claims, n) for n in names]
    stated = {d["name"]: d for d in p.lean_json(script("Stated"), *p.all_modules(), "--", *full)}
    here, asked = {n: [c for c, _ in l] for n, l in chal.certifications(p).items()}, share.asked(p)
    states = {n: s if (s := stated[n]["states"]) in here or s in asked else None for n in full}
    ids, data, statements = record_ids(p, index)[0], prints.project(p), chal.objected(p)
    about_ = {}
    if own := [c for c in {*states.values()} if c in here]:
        from .claims import tell

        told, limits = tell(p, own), trust.limits(p, index, own)
        for c in own:
            ch = chal.about(told, c, limits.get(c), data)
            about_[c] = (
                ch["fingerprint"],
                chal.given(
                    [x for x in here[c] if chal.same(x, ch)] or here[c],
                    statements,
                    c,
                    ch["fingerprint"],
                ),
                ch["limits"],
            )
    for c in {*states.values()} - {None, *own}:
        about_[c] = (
            asked[c]["fingerprint"],
            chal.given(asked[c]["all"], statements, c, asked[c]["fingerprint"]),
            trust.limits(p, [{"name": n} for n in asked[c]["beside"]], [c]).get(c),
        )
    wrong = marked(p, ids)
    said, _ = chal.weighed(p, [(n, states[n]) for n in full], about_, wrong, statements)
    if chal.rechecked(p, full):
        for n in full:
            if bad := chal.rechecked(p, [n]):
                said[n] = {**said[n], "verdict": "refused", "why": bad}
    found, authors, runs = trust.whose(p, full), trust.authors(p, index), trust.runs(p, index)
    doc = lambda n: (
        entry[n]["doc"]
        if n in entry
        else next(
            (
                share.one_line(k.bundle["words"][n], 5000)
                for k in theirs.values()
                if n in k.bundle["words"]
            ),
            "",
        )
    )
    owner = lambda n: next((k for k in theirs.values() if n.startswith(f"Organum.{k.key}.")), None)
    names_ = dict(p.known)

    def record(r, who):
        n, k = r["name"], owner(r["name"])
        mine = next((x for x in p.records if n == f"Organum.{p.name}.{x['name']}"), None)
        fp = (
            k.bundle["records"][n]["fingerprint"]
            if k and n in k.bundle["records"]
            else data.record(n, doc(n))
            if n in entry
            else None
        )
        run = (
            rec.run_details(mine)
            if mine and mine.get("run")
            else k and k.bundle["records"].get(n, {}).get("run")
        )
        says = [s for s in statements if fp in s["about"]]
        person = lambda s: {
            "who": s["tag"],
            "called": share.one_line(names_.get(s["tag"]) or s["called"], 60),
            "day": s["when"][:10] or "unknown",
        }
        note = rec.notes(p, "compared").get(ids.get(n))
        return {
            "name": n,
            "fingerprint": fp,
            "entered_by": who[n] or "unknown",
            "called": k.called(80) if k else names_.get(who[n] or "", "unknown"),
            "day": r["entered"] or "unknown",
            "source": r["source"] or "unknown",
            "came_in": share.one_line(r["route"] or "unknown", 5000),
            "ran": n in runs,
            **({"run": run, "unknown": trust.unknowns(run)} if run else {}),
            "made_from": r["from"],
            **({"original": o} if (o := original(n, mine, k)) else {}),
            "words": doc(n),
            "wrong": n in wrong,
            "compared": (
                [
                    {
                        "who": note.get("who") or "unknown",
                        "called": note["by"],
                        "ai": note["ai"],
                        "with": note["source"],
                        "rows": note["rows"],
                        "day": note["when"][:10],
                    }
                ]
                if note
                else []
            )
            + [
                {
                    **person(s),
                    "ai": bool(s["ai"]),
                    "with": share.one_line(s["with"]),
                    "rows": share.one_line(s["rows"], 60),
                }
                for s in says
                if s["says"] in ("compared", "source")
            ],
            "objections": [
                {
                    **person(s),
                    "ai": share.one_line(s["ai"], 60),
                    "why": share.one_line(s["why"]) or "unknown",
                }
                for s in says
                if s["says"] == "wrong" and s["tag"] != who[n]
            ],
        }

    def original(n, mine, k):
        if k:
            return k.bundle["records"].get(n, {}).get("original")
        return (
            {"fingerprint": rec.original_hash(p, mine), "kept": True}
            if mine and (mine.get("originals") or mine.get("fetched_from"))
            else None
        )

    noticed, out = chal.notices(p, [*stated.values()], statements, data), []
    for n in full:
        s, x, c = stated[n], said[n], states[n]
        who = {o["record"]: o["who"] for o in trust.origins(p, found[n])}
        records = [record(r, who) for r in sorted(found[n]["records"], key=lambda r: r["name"])]
        days = [
            share.looks(p).get(k.key)
            for k in theirs.values()
            if any(owner(r["name"]) is k for r in records)
        ]  # one for each work that a record is from
        certified = chal.told(about_[c][1], statements, p.known, chal.makers(p, c)) if c else []
        used = {
            *s["records"]
        }  # what the statement uses, and what those records were worked out or made from
        stand = (
            [y for y in certified if y["id"] in x["certified"]]
            if x["verdict"] == "accepted"
            else [
                y
                for y in certified
                if y["signed"]
                and not y["wrong"]
                and next(z for z in about_[c][1] if chal.name_of(z) == y["id"])["fingerprint"]
                == about_[c][0]
            ]
        )
        module = entry[n]["module"] if n in entry else None
        challenge = c and {
            "name": c,
            "words": doc(c),
            "written_by": authors.get(c, "unknown"),
            "certifications": certified,
            "limits": about_[c][2] or None,
        }
        out.append(
            {
                "form": FORM,
                "name": n,
                "verdict": SAID[x["verdict"]],
                "why_not_accepted" if x["verdict"] == "proved" else "why_refused": x["why"],
                "statement": s["says"],
                "relies_on": {
                    "records": [r for r in records if r["name"] in used],
                    "typed": chal.typed_in(
                        [s["says"], *(d["lean"] for d in s["definitions"] if not d["record"])]
                    ),
                    "definitions": [
                        {
                            "name": d["name"],
                            "lean": d["lean"],
                            "words": doc(d["name"]),
                            "written_by": authors.get(d["name"], "a library"),
                        }
                        for d in s["definitions"]
                        if not d["record"]
                    ],
                },
                **({"from_other_libraries": s["others"]} if s["others"] else {}),
                "proof_only": {"records": [r for r in records if r["name"] not in used]},
                **({} if records else {"no_record": "Nothing behind this came in as a record."}),
                "notices": noticed.get(n, []),
                **({"made_without_being_entered": found[n]["made"]} if found[n]["made"] else {}),
                "words": doc(c or n),
                "words_certified": bool(stand),
                **({} if stand else {"about_the_words": NOT_CERTIFIED}),
                "challenge": challenge,
                "answered_by": {"who": authors.get(n, "unknown"), "ais": trust.helped(p, module)},
                "lean": {
                    "name": "Lean",
                    "version": (p.root / "lean-toolchain").read_text(encoding="utf-8").strip(),
                    "faulty": share.faulty_list(),
                },
                "checked": {
                    "who": p.submitter,
                    "called": p.who,
                    "when": datetime.datetime.now(datetime.timezone.utc).strftime(
                        "%Y-%m-%dT%H:%M:%SZ"
                    ),
                },
                "looked_for_corrections": min(days) if days and all(days) else "never",
            }
        )
        if out[-1].get("why_refused", 0) is None:
            del out[-1]["why_refused"]
    return out
