"""Whether this tool follows the rules that every Organum program shares: `python -m organum.case CASE` answers one case of the test set
in `cases/`. It asks the same functions that the commands use, and decides nothing itself."""

import base64
import json
import os
import re
import sys
import tempfile
from pathlib import Path

from . import cli, keys, prints, share, trust, verdicts
from . import records as rec
from . import signatures as sig
from .platform import organum, shared
from .project import Problem, Project, build, find_lean, write
from .template import template, without_example


def verdict(why, **more):
    return {"verdict": "refuse", "why": why} if why else {"verdict": "accept", **more}


def tag(g):
    return {"tag": keys.tag(g["key"])}


def signed(g):
    """A maker's signature on what they made."""
    return verdict(share.unsigned(json.loads(g["entry"]), g["entry"].encode(), g["signature"]))


def key(g):
    """Work of a maker whose keys are known already, as one list or as several that part, signed at a certain time by the last of the keys it names."""
    offer = {
        "tag": "t",
        "digest": "d",
        "signed": True,
        "keys": g["offered"],
        "attestation": {
            "check": "c",
            "computer": "github-hosted",
            "digest": "d",
            "repository": "r",
            "time": g["time"],
        },
    }
    return verdict(
        shared(
            policy={
                "checks": ["c"],
                "blocked": [],
                "keys": [
                    ["t", l]
                    for l in (
                        g["known"]
                        if g["known"] and isinstance(g["known"][0], list)
                        else [g["known"]]
                    )
                ],
                "allowed": ["t"],
            },
            offers=[offer],
        )["unused"][0][0]
    )


def intake(g):
    return verdict(
        "it leaves something blank" if shared(intakes=[g])["incomplete"][0] else None,
        ran=shared(routes=[g["route"]])["ran"][0],
    )


def run(g):
    return verdict(shared(run=g)["unrun"])


def mark(g):
    return verdict(
        shared(mark=g["retraction"])["unmarked"], counts=bool(shared(marks=[g])["wrong"])
    )


def file(g):
    """A signed file, before anybody else's check of it."""
    c = json.loads(share.inspect(base64.b64decode(g["zip"]), []))
    return verdict(None, entry=c["entry"])


def started(folder, text):
    """A project with this one Lean file."""
    who = found[1] if (found := re.search(r'submitter := "([0-9a-f]{32})"', text)) else keys.start()
    for f, t in template("Ponds", who, "tester").items():
        write(folder / f, t)
    p = Project(folder)
    rec.refresh(p)
    without_example(p)
    write(folder / "Ponds" / "Claims.lean", text)
    build(folder)
    return Project(folder)


def fingerprint(g):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        p = started(Path(d).resolve(), g["library"])
        entry = next(
            (e for e in p.index(organum() / "scripts" / "Entries.lean") if e["name"] == g["name"]),
            None,
        )
        if not entry:
            raise Problem(f"no {g['name']}")
        data, words = prints.project(p), entry["doc"]
        return {
            "fingerprint": data.record(g["name"], words)
            if entry["kind"] == "record"
            else data.challenge(g["name"], words, None)
        }


def answer(g):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        d = Path(d).resolve()
        p, home = started(d / "Ponds", g.get("certified") or g["library"]), os.getcwd()
        write(d / "answer.lean", g["answer"])
        os.chdir(p.root)
        try:
            index = lambda: p.index(organum() / "scripts" / "Entries.lean")
            if g.get("certified"):
                _, ch, ids, _ = cli.to_certify(p, g["challenge"])
                cli.chal.keep(p, index(), ch, ids, "the test set")
                write(p.root / "Ponds" / "Claims.lean", g["library"])
            ids = cli.record_ids(p, index())[0]
            for r in g.get("wrong", []):
                rec.note(
                    p,
                    "retractions",
                    ids[r],
                    {
                        "record": ids[r],
                        "reason": "it is wrong",
                        "who": p.submitter,
                        "by": "tester",
                        "when": keys.now(),
                    },
                )
            a = cli.argparse.Namespace(
                challenge=g["challenge"], file="answer.lean", name=None, ai=None
            )
            no, said = quiet(lambda: cli.submit(p, a, d / "answer.lean"))
            if no:
                return verdict(said)
            (x,) = [
                e
                for e in index()
                if e["module"] == "Ponds.Answers.Answer" and e["name"].endswith(".answer")
            ]
            return verdict(
                None,
                records=sorted(x["records"]),
                ran=sorted({*x["records"]} & trust.runs(p, index())),
            )
        finally:
            os.chdir(home)


def result(g):
    """What may be said of a theorem in the library, with its certifications and with what people say of its records, definitions and certifications.
    Whoever isn't the maker of the library signs with a key made for this case, and is named again by the tag that the case gives them."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        p, home = started(Path(d).resolve() / "Ponds", g["library"]), os.getcwd()
        os.chdir(p.root)
        try:
            people, given = {}, []

            def key(who):
                return people.setdefault(who, keys.own(keys.start()))

            def signs(who, *a, day=None, **more):
                sig.keep(
                    p,
                    item := sig.sign(
                        key(who),
                        "somebody",
                        *a,
                        when=None if day is None else day and day + "T12:00:00Z",
                        **more,
                    ),
                )
                return sig.read(item)

            for c in g["certified"]:
                write(p.root / "Ponds" / "Claims.lean", c["library"])
                index, ch, ids, _ = cli.to_certify(p, c["challenge"])
                if c["by"] == p.submitter:
                    f = cli.chal.keep(p, index, ch, ids, c["ai"] or None)[1]
                elif c["signed"]:
                    f = cli.chal.write_down(
                        p,
                        index,
                        cli.chal.signed_by(
                            [signs(c["by"], [ch["fingerprint"]], "certified", ai=c["ai"])],
                            ch["name"],
                            ch["fingerprint"],
                        )[0],
                        ch,
                        ids,
                    )
                else:
                    f = cli.chal.write_down(
                        p,
                        index,
                        {
                            "who": key(c["by"])["tag"],
                            "by": c["ai"] or "somebody",
                            "ai": bool(c["ai"]),
                            "when": keys.now(),
                        },
                        ch,
                        ids,
                    )
                given.append((c, json.loads(f.read_text(encoding="utf-8"))))
            write(p.root / "Ponds" / "Claims.lean", g["library"])
            build(p.root)
            index = p.index(organum() / "scripts" / "Entries.lean")
            ids, data, about = cli.record_ids(p, index)[0], prints.project(p), {}
            for s in g["said"]:
                what, name, *by = s["about"]
                own = {
                    "reason": s["why"],
                    "who": p.submitter,
                    "by": "tester",
                    "when": s["day"] and s["day"] + "T12:00:00Z",
                }
                if what == "certification":
                    x = next(x for c, x in given if (c["challenge"], c["by"]) == (name, *by))
                    if s["who"] == p.submitter == by[0]:
                        f = next(
                            f
                            for c, f in cli.chal.certifications(p)[name]
                            if cli.chal.name_of(c) == cli.chal.name_of(x)
                        )
                        write(f, json.dumps({**x, "wrong": own}))
                        continue
                    which = cli.chal.name_of(x)
                elif what == "record":
                    if s["who"] == p.submitter:
                        rec.note(p, "retractions", ids[name], {"record": ids[name], **own})
                        continue
                    which = data.record(name, next(e["doc"] for e in index if e["name"] == name))
                else:
                    which = cli.chal.noted(p, {name: what == "statement"}, data)[name]
                about[which] = s["about"]
                signs(s["who"], [which], s["says"], why=s["why"], day=s["day"])
            (v,) = verdicts.of(p, [g["name"]])
        finally:
            os.chdir(home)
    called = {k["tag"]: who for who, k in people.items()} | {p.submitter: p.submitter}
    records, certified = (
        [*v["relies_on"]["records"], *v["proof_only"]["records"]],
        (v["challenge"] or {"certifications": []})["certifications"],
    )
    said = lambda what, x: {
        "who": called[x["who"]],
        "about": what,
        "why": x["why"],
        "day": x["day"],
    }
    stand = [c for c in certified if c["signed"] and not c["wrong"] and v["words_certified"]]
    return {
        "verdict": v["verdict"],
        "why": v.get("why_refused") or v.get("why_not_accepted"),
        "uses": sorted(r["name"] for r in v["relies_on"]["records"]),
        "proof_only": sorted(r["name"] for r in v["proof_only"]["records"]),
        "typed": sorted(v["relies_on"]["typed"]),
        "made_from": {r["name"]: r["made_from"] for r in records},
        "words_certified": v["words_certified"],
        "certified_by": sorted(called[c["who"]] for c in stand),
        "certified_by_ai": sorted(c["called"] for c in stand if c["ai"]),
        "objections": [said(["record", r["name"]], o) for r in records for o in r["objections"]]
        + [said(about[c["id"]], o) for c in certified for o in c["objections"]],
        "notices": [
            said(next(a for a in about.values() if a[1] == n["about"]), n) for n in v["notices"]
        ],
    }


def quiet(f):
    import contextlib
    import io

    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        r = f()
    return r, " ".join(out.getvalue().split())[:400]


KINDS = {
    f.__name__: f for f in (tag, signed, key, intake, run, mark, file, fingerprint, answer, result)
}


def main():
    case = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    find_lean()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        os.environ["ORGANUM_ME"] = str(
            Path(d) / "me.toml"
        )  # keys made on the way are for this case only
        try:
            out = KINDS[case["kind"]](case["given"])
        except Problem as e:
            out = verdict(str(e))
    print(json.dumps(out, ensure_ascii=False))


if __name__ == "__main__":
    main()
