"""Whether this tool follows the rules that every Organum program shares: `python -m organum.case CASE` answers one case of the test set
in `cases/`. It asks the same functions that the commands use, and decides nothing itself."""
import base64, json, os, re, sys, tempfile
from pathlib import Path

from . import cli, keys, prints, records as rec, share, trust
from .platform import organum, shared
from .project import Problem, Project, build, find_lean, write
from .template import template, without_example


def verdict(why, **more): return {"verdict": "refuse", "why": why} if why else {"verdict": "accept", **more}


def tag(g): return {"tag": keys.tag(g["key"])}


def signed(g):
    """A maker's signature on what they made."""
    return verdict(share.unsigned(json.loads(g["entry"]), g["entry"].encode(), g["signature"]))


def key(g):
    """Work of a maker whose keys are known already, as one list or as several that part, signed at a certain time by the last of the keys it names."""
    offer = {"tag": "t", "digest": "d", "signed": True, "keys": g["offered"], "attestation": {"check": "c", "computer": "github-hosted", "digest": "d", "repository": "r", "time": g["time"]}}
    return verdict(shared(policy={"checks": ["c"], "blocked": [], "keys": [["t", l] for l in (g["known"] if g["known"] and isinstance(g["known"][0], list) else [g["known"]])], "allowed": ["t"]}, offers=[offer])["unused"][0][0])


def intake(g): return verdict("it leaves something blank" if shared(intakes=[g])["incomplete"][0] else None, ran=shared(routes=[g["route"]])["ran"][0])


def run(g): return verdict(shared(run=g)["unrun"])


def mark(g):
    return verdict(shared(mark=g["retraction"])["unmarked"], counts=bool(shared(marks=[g])["wrong"]))


def file(g):
    """A signed file, before anybody else's check of it."""
    c = json.loads(share.inspect(base64.b64decode(g["zip"]), []))
    return verdict(None, entry=c["entry"])


def started(folder, text):
    """A project with this one Lean file."""
    who = found[1] if (found := re.search(r'submitter := "([0-9a-f]{32})"', text)) else keys.start()
    for f, t in template("Ponds", who, "tester").items(): write(folder / f, t)
    p = Project(folder)
    rec.refresh(p); without_example(p)
    write(folder / "Ponds" / "Claims.lean", text)
    build(folder)
    return Project(folder)


def fingerprint(g):
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        p = started(Path(d).resolve(), g["library"])
        entry = next((e for e in p.index(organum() / "scripts" / "Entries.lean") if e["name"] == g["name"]), None)
        if not entry: raise Problem(f"no {g['name']}")
        data, words = prints.project(p), entry["doc"]
        return {"fingerprint": data.record(g["name"], words) if entry["kind"] == "record" else data.challenge(g["name"], words, None)}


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
            for r in g.get("wrong", []): rec.note(p, "retractions", ids[r], {"record": ids[r], "reason": "it is wrong", "who": p.submitter, "by": "tester", "when": keys.now()})
            a = cli.argparse.Namespace(challenge=g["challenge"], file="answer.lean", name=None, ai=None)
            no, said = quiet(lambda: cli.submit(p, a, d / "answer.lean"))
            if no: return verdict(said)
            x, = [e for e in index() if e["module"] == "Ponds.Answers.Answer" and e["name"].endswith(".answer")]
            return verdict(None, records=sorted(x["records"]), ran=sorted({*x["records"]} & trust.runs(p, index())))
        finally: os.chdir(home)


def quiet(f):
    import contextlib, io
    out = io.StringIO()
    with contextlib.redirect_stdout(out): r = f()
    return r, " ".join(out.getvalue().split())[:400]


KINDS = {f.__name__: f for f in (tag, signed, key, intake, run, mark, file, fingerprint, answer)}


def main():
    case = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    find_lean()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        os.environ["ORGANUM_ME"] = str(Path(d) / "me.toml")      # keys made on the way are for this case only
        try: out = KINDS[case["kind"]](case["given"])
        except Problem as e: out = verdict(str(e))
    print(json.dumps(out, ensure_ascii=False))


if __name__ == "__main__": main()
