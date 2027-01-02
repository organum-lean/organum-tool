"""The claims a paper starts from: a main claim, the simpler claims that carry it, and how each is tested.

Each has a [[claims]] entry in organum.toml. Its statement is a Lean definition over results that may not exist yet, so
it can be written first and edited freely. `organum freeze` saves it just before its test runs. After that a change needs
a new version with a reason, and the old one stays in claims/. What a claim says, whether it can fail, what answers it
and which steps up are proved is read from Lean, never from the entry."""

import datetime
import hashlib
import json
import re

from . import trust
from .project import Problem, run, script, write

ROLES = ("main", "part", "side", "future")
FIELDS = {"name", "role", "supports", "because", "leaves_out", "test", "sample", "reports", "words"}


def entries(p):
    """The [[claims]] entries, checked on their own."""
    seen = {}
    for c in p.claims:
        name = c.get("name", "")
        if not re.fullmatch(r"[^\W\d][\w.']*", name):
            raise Problem(
                f"organum.toml: a [[claims]] entry needs a `name` that is one word, got {name!r}"
            )
        if name in seen:
            raise Problem(f"organum.toml: two claims are named {name}")
        if set(c) - FIELDS:
            raise Problem(
                f"organum.toml: claim {name} has an unknown field {min(set(c) - FIELDS)!r}. The fields are {', '.join(sorted(FIELDS))}"
            )
        if c.get("role", "part") not in ROLES:
            raise Problem(f"organum.toml: claim {name}: `role` is one of {', '.join(ROLES)}")
        seen[name] = c
    for name, c in seen.items():
        above = c.get("supports")
        if above and above not in seen:
            raise Problem(
                f"organum.toml: claim {name} supports {above}, which has no [[claims]] entry"
            )
        path = [name]
        while above:
            if above in path:
                raise Problem(
                    f"organum.toml: claims support each other in a circle: {' -> '.join([*path, above])}"
                )
            path.append(above)
            above = seen[above].get("supports")
    if sum(c.get("role") == "main" for c in seen.values()) > 1:
        raise Problem("organum.toml: only one claim can have the role `main`")
    return seen


def find(index, name, what):
    """The one declaration a short name means."""
    full = [e["name"] for e in index if e["name"] == name or e["name"].endswith("." + name)]
    if len(full) == 1:
        return full[0]
    raise Problem(
        f"organum.toml: {what} {name}: "
        + (
            f"write more of its name: {', '.join(full)}"
            if full
            else "no Lean definition has that name"
            ". Write it in Lean, or give the claim `words` if Lean cannot state it"
        )
    )


def tell(p, names):
    return {d["name"]: d for d in p.lean_json(script("Read"), *p.all_modules(), "--", *names)}


def typed(told, claims, stated):
    """The claims that name no record but have figures typed in. The made-up results that show a claim can hold or fail are known to be made up."""
    ours = {s["lean"] for s in stated if "lean" in s}
    return [
        c["name"]
        for c in claims
        if not c["records"]
        and (t := told.get(c["name"], {})).get("typed")
        and not any(a["claim"] in ours for a in t["about"])
    ]


def read(p, index, challenges=()):
    """What a person reads about each declaration, and the state of each claim. `challenges` are read like claims."""
    named = entries(p)
    stated = {n: find(index, n, "claim") for n, c in named.items() if "words" not in c}
    samples = {
        n: find(index, c["sample"], f"the sample of claim {n},")
        for n, c in named.items()
        if "sample" in c
    }
    told = tell(p, {*stated.values(), *samples.values(), *challenges})
    short = {full: n for n, full in stated.items()}
    about = [(d["name"], a) for d in told.values() for a in d.get("about", [])]
    out = [state(p, n, c, stated, samples.get(n), told, short, about) for n, c in named.items()]
    ran = trust.runs(p, index) if any(s["answers"] for s in out) else ()
    for s in out:
        for a in s["answers"]:
            a["ran"] = [r for r in a["records"] if r in ran]
    return told, out


def state(p, name, c, stated, sample, told, short, about):
    s = {
        "name": name,
        "role": c.get("role", "part"),
        "supports": c.get("supports"),
        "because": c.get("because"),
        "leaves_out": c.get("leaves_out"),
        "test": c.get("test"),
        "versions": versions(p, name),
    }

    def link(
        full,
    ):  # the theorem that carries the claim above, with all else it needs; the one that needs least
        found = [
            {
                "theorem": t,
                "with": [short.get(x, x) for x in a["from"] if x != full],
                "assumes": a["assumes"],
            }
            for t, a in about
            if a["claim"] == stated.get(s["supports"]) and a["holds"] and full in a["from"]
        ]
        return min(found, key=lambda l: len(l["with"]) + len(l["assumes"]), default=None)

    if "words" in c:
        return {
            **s,
            "kind": "words",
            "says": c["words"],
            "link": None,
            "answers": [],
            "changed": False,
        }
    full = stated[name]
    general = (
        told.get(full, {}).get("asks") and not told[full]["claim"]
    )  # it takes no results: a proof settles it
    if not general and not told.get(full, {}).get("claim"):
        raise Problem(
            f"claim {name}: `{full}` must be a described definition that gives a Prop, usually from the results, such as "
            f"`def {name} (rows : List Row) : Prop := ...`"
        )
    mine = [(t, a) for t, a in about if a["claim"] == full and a["fixed"]]
    made_up = {
        a["holds"] for t, a in mine if not a["records"] and not a["assumes"] and not a["from"]
    }
    fits = sample and {
        r
        for t, a in about
        if a["claim"] == sample and a["holds"] and a["fixed"]
        for r in a["records"]
    }
    answers = [
        {
            "theorem": t,
            "holds": a["holds"],
            "records": a["records"],
            "numbers": a["numbers"],
            "assumes": [*a["assumes"], *(short.get(x, x) for x in a["from"])],
            "sample": None if not sample else bool(fits) and set(a["records"]) <= fits,
        }
        for t, a in mine
        if a["records"]
    ]
    proved = [t for t, a in mine if a["holds"] and not a["assumes"] and not a["from"]]
    kind = (
        ("proved" if proved else "unproved")
        if general
        else "reports"
        if c.get("reports")
        else "can fail"
        if made_up == {True, False}
        else "unclear"
    )
    text = "\n".join(
        f"{n} : {t}" for f in filter(None, (full, sample)) for n, t in sorted(told[f]["defined"])
    )
    s |= {
        "lean": full,
        "sample": sample,
        "kind": kind,
        "says": told[full]["doc"],
        "link": link(full),
        "answers": [] if general else answers,
        "made_up": sorted(made_up),
        "fingerprint": hashlib.sha256(
            "\n".join(
                [text, told[full]["doc"], c.get("test", ""), kind if kind == "reports" else ""]
            ).encode()
        ).hexdigest()[:12],
        "defined": sorted({n for f in filter(None, (full, sample)) for n, _ in told[f]["defined"]}),
    }
    return {
        **s,
        "changed": bool(s["versions"]) and s["versions"][-1]["fingerprint"] != s["fingerprint"],
    }


# ---------------------------------------------------------------- versions


def file(p, name, n):
    return p.root / "claims" / f"{name}.v{n}.json"


def versions(p, name):
    """The frozen versions of a claim, oldest first. One that was edited after Git first kept it is refused."""
    out = []
    while (f := file(p, name, len(out) + 1)).is_file():
        try:
            v = json.loads(f.read_text(encoding="utf-8"))
        except json.JSONDecodeError as e:
            raise Problem(f"{f.relative_to(p.root).as_posix()}: {e}")
        v["git"], first = kept(p, f)
        if first is not None and json.loads(first) != {k: x for k, x in v.items() if k != "git"}:
            raise Problem(
                f"{f.relative_to(p.root).as_posix()} was edited after it was frozen. Put it back: git checkout {v['git']['commit']} -- {f.relative_to(p.root).as_posix()}"
            )
        out.append(v)
    return out


def kept(p, f):
    """The commit that first held a file, whether a remote has it, and what the file said then."""
    git = lambda *a: run(["git", *a], p.root).stdout.strip()
    rel = "./" + f.relative_to(p.root).as_posix()
    log = git("log", "--diff-filter=A", "--format=%h %cI", "--", rel).splitlines()
    if not log:
        return None, None
    commit, when = log[-1].split()
    return {
        "commit": commit,
        "when": when,
        "pushed": bool(git("branch", "-r", "--contains", commit)),
    }, run(["git", "show", f"{commit}:{rel}"], p.root).stdout


def freeze(p, index, claim, results, note):
    """Save a claim as its next version."""
    name, n = claim["name"], len(claim["versions"]) + 1
    if claim["kind"] == "words":
        raise Problem(f"{name} is argued in words, so there is nothing for a test to answer")
    if claim["kind"] in ("proved", "unproved"):
        raise Problem(
            f"{name} takes no results, so there is no test to freeze it for: a proof settles it"
        )
    if claim["kind"] == "unclear":
        lacks = " and ".join(
            f"one where it {'holds' if x else 'fails'}"
            for x in (True, False)
            if x not in claim["made_up"]
        )
        raise Problem(
            f"{name}: show that the test can decide it, with a theorem on made-up results: {lacks}.\n"
            "If it only reports a level that any result would satisfy, say `reports = true` in its entry instead"
        )
    if not claim["test"]:
        raise Problem(f'{name}: say in its entry how the results will be got: test = "..."')
    if n > 1 and not claim["changed"]:
        raise Problem(f"{name} has not changed since version {n - 1} was frozen")
    if n > 1 and not note:
        raise Problem(f'{name}: say why it changed since version {n - 1}: --note "..."')
    if results == "unseen" and claim["answers"]:
        raise Problem(
            f"{name} is already answered by {claim['answers'][0]['theorem']}, so its results were seen: use --results seen"
        )
    bad = [e["name"] for e in index if e["name"] in claim["defined"] and "sorryAx" in e["axioms"]]
    if bad:
        raise Problem(f"{name} is not finished: {', '.join(bad)} uses `sorry`")
    f, lines = file(p, name, n), {}
    mods = p.modules()
    for e in index:
        if e["name"] in claim["defined"] and e["lines"]:
            lines[e["name"]] = "\n".join(
                mods[e["module"]]
                .read_text(encoding="utf-8")
                .splitlines()[e["lines"][0] - 1 : e["lines"][1]]
            )
    write(
        f,
        json.dumps(
            {
                "claim": claim["lean"],
                "version": n,
                "frozen": datetime.datetime.now(datetime.timezone.utc).strftime(
                    "%Y-%m-%dT%H:%M:%SZ"
                ),
                "results": results,
                "note": note or "",
                "says": claim["says"],
                "test": claim["test"],
                "kind": claim["kind"],
                "supports": claim["supports"],
                "fingerprint": claim["fingerprint"],
                "lean": lines,
            },
            indent=1,
            ensure_ascii=False,
        )
        + "\n",
    )
    return f


# ---------------------------------------------------------------- in words


def status(s):
    """Where a claim stands, in a few words."""
    if s["kind"] == "words":
        return "argued in words, not checked"
    if s["kind"] == "proved":
        return "proved, whatever the results"
    if s["kind"] == "unproved":
        return "takes no results, and is not proved yet"
    v = s["versions"][-1] if s["versions"] else None
    if s["changed"]:
        stage = f"CHANGED since version {v['version']} was frozen"
    elif not v:
        stage = "draft, never frozen" if s["answers"] else "draft"
    else:
        stage = f"version {v['version']}, frozen {v['frozen'][:10]} " + (
            "before its results" if v["results"] == "unseen" else "AFTER its results were seen"
        )
    kind = {
        "reports": "only reports",
        "can fail": "can fail",
        "unclear": "not shown to be able to fail",
    }[s["kind"]]
    return f"{kind}; {stage}; " + ("; ".join(answer(s, a) for a in s["answers"]) or "no answer yet")


def answer(s, a):
    said = (
        ("reported" + (f" {', '.join(a['numbers'])}" if a["numbers"] else ""))
        if s["kind"] == "reports" and a["holds"]
        else "HOLDS"
        if a["holds"]
        else "DOES NOT HOLD"
    )
    return (
        f"{said} on {', '.join(r.rsplit('.', 1)[-1] for r in a['records'])}"
        + (" (a program's run, which Lean didn't check)" if a.get("ran") else "")
        + (f", assuming {'; '.join(a['assumes'])}" if a["assumes"] else "")
        + (", but its sample was not shown to fit" if a["sample"] is False else "")
    )


def step(s):
    """How a claim carries the one above it."""
    if not s["supports"]:
        return None
    if l := s["link"]:
        return (
            f"proved to carry {s['supports']}"
            + (f", together with {', '.join(l['with'])}" if l["with"] else "")
            + (f", assuming {'; '.join(l['assumes'])}" if l["assumes"] else "")
            + f" ({l['theorem'].removeprefix('Organum.')})"
        )
    return f"argued to carry {s['supports']}: " + (s["because"] or "NO REASON GIVEN")


def ordered(claims):
    """(depth, claim), from the main claim down to its tests, then the side claims, then what is left for the future."""
    out = []

    def down(s, d):
        out.append((d, s))
        for x in claims:
            if x["supports"] == s["name"]:
                down(x, d + 1)

    for role in ("main", "part", "side", "future"):
        for s in claims:
            if s["role"] == role and not s["supports"]:
                down(s, 0)
    return out


HEADS = {
    "main": "Main claim, and what carries it",
    "part": "Other claims",
    "side": "Side claims",
    "future": "For the future, not supported here",
}


def sections(claims):
    """The same, under the heading each belongs to."""
    out = []
    for d, s in ordered(claims):
        if not d and (not out or out[-1][0] != HEADS[s["role"]]):
            out.append((HEADS[s["role"]], []))
        out[-1][1].append((d, s))
    return out


def tree(claims):
    lines = []
    for head, items in sections(claims):
        lines += ["", head + ":"]
        for d, s in items:
            pad = "  " * (d + 1)
            lines += [f"{pad}{s['name']}: {' '.join(s['says'].split())}", f"{pad}  {status(s)}"]
            if s["supports"]:
                lines.append(f"{pad}  {step(s)}")
    return "\n".join(lines[1:])
