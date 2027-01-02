"""Which proofs Lean's kernel has already checked from their text, so that an answer that builds on a hundred others doesn't have all of them
checked from nothing once more. Only `organum answer` uses this. `organum check`, a verdict and publishing check everything each time.

A theorem counts as checked only if its text is the same down to the last definition that it rests on, apart from the names of bound variables, for the same Lean and the same programs. That text is
made into one fingerprint, in which each name stands for all that is behind it. The fingerprints are kept beside the tool and never in a project, so
nobody can hand them over with their work, and only an answer that was compiled in a sealed space, which can't write there, is checked this way. If the
file with them is missing or damaged, everything is checked."""

import hashlib
import json
from importlib.metadata import version
from pathlib import Path

# What a number beside these words in Lean's export format points to. Other numbers stand for themselves.
NAMES = {"name", "all", "induct", "typeName", "levelParams", "ctor", "ctors"}
TERMS = {"type", "value", "body", "fn", "arg", "struct", "expr", "rhs"}
COUNTS = {
    "bvar", "idx", "cidx", "numFields", "numParams", "numIndices", "numMinors", "numMotives", "numNested", "nfields", "regular",
}  # fmt: skip
# What a written-out number or text rests on, though no line names it.
BUILT_IN = {
    "natVal": (("Nat",),),
    "strVal": (("String",), ("String", "ofList"), ("Char",), ("Char", "ofNat")),
}


def mark(x):
    return hashlib.sha256(
        json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def read(text):
    """What `leanexport` wrote: the names of the theorems and of the axioms, and for each line of a theorem its name and its fingerprint, which
    is None where something behind it isn't known."""
    names, called, levels = {0: []}, {0: ""}, {0: "zero"}
    terms, within = (
        {},
        {},
    )  # of each term, its fingerprint; the names that it uses itself, and its parts
    behind, theorems, axioms = (
        {},
        {},
        set(),
    )  # `behind`: of each name, the fingerprint of all that is behind it

    def told(v, key, roots):
        """A part of a line in which every number is replaced by what it points to. The terms in it are added to `roots`."""
        if isinstance(v, dict):
            return {k: told(x, k, roots) for k, x in v.items()}
        if isinstance(v, list):
            return [told(x, key, roots) for x in v]
        if isinstance(v, bool) or not isinstance(v, int) or key in COUNTS:
            return v
        if key in NAMES:
            return names[v]
        if key in TERMS:
            roots.append(v)
            return terms[v]
        raise ValueError(f"a number beside {key}")

    def used(roots):
        out, seen, todo = set(), set(), [*roots]
        while todo:
            if (i := todo.pop()) not in seen:
                seen.add(i)
                own, parts = within[i]
                out.update(own)
                todo += parts
        return out

    with text.open(encoding="utf-8") as f:
        for at, line in enumerate(f):
            x = json.loads(line)
            if "in" in x:
                part = x.get("str") or x["num"]
                last = part["str"] if "str" in part else part["i"]
                names[x["in"]] = [*names[part["pre"]], last]
                called[x["in"]] = ".".join(filter(None, [called[part["pre"]], str(last)]))
            elif "il" in x:
                i, (kind, v) = x.pop("il"), *x.items()
                to = names if kind == "param" else levels
                levels[i] = mark([kind, *(to[j] for j in (v if isinstance(v, list) else [v]))])
            elif "ie" in x:
                i, (kind, v) = x.pop("ie"), *x.items()
                own, parts = (), []
                if kind == "sort":
                    says = levels[v]
                elif kind == "const":
                    own = (tuple(names[v["name"]]),)
                    says = [names[v["name"]], [levels[u] for u in v["us"]]]
                else:
                    if kind in ("lam", "forallE", "letE"):
                        # the kernel doesn't look at these, and a term may stand there as another wrote it, with other names
                        v = {k: y for k, y in v.items() if k not in ("name", "binderInfo")}
                    says = told(v, kind, parts)
                    if kind == "proj":
                        own = (tuple(names[v["typeName"]]),)
                    elif kind in BUILT_IN:
                        own = BUILT_IN[kind]
                terms[i], within[i] = mark([kind, says]), (own, parts)
            elif "meta" not in x:
                ((kind, v),) = x.items()
                roots = []
                says = told(v, kind, roots)
                own = (
                    [y["name"] for k in ("types", "ctors", "recs") for y in v[k]]
                    if kind == "inductive"
                    else [v["name"]]
                )
                mine = {tuple(names[n]) for n in own}
                if mine & behind.keys():
                    raise ValueError("a name that stands there twice")
                # What is built into Lean needn't stand in the text. Then it says so. Anything else that is missing leaves no fingerprint.
                there = {
                    n: behind.get(
                        n, "built in" if n in BUILT_IN["strVal"] + BUILT_IN["natVal"] else None
                    )
                    for n in used(roots) - mine
                }
                one = (
                    None
                    if None in there.values()
                    else mark(
                        [kind, says, sorted([list(map(str, n)), h] for n, h in there.items())]
                    )
                )
                if one:
                    behind.update(dict.fromkeys(mine, one))
                if kind == "thm":
                    theorems[at] = called[v["name"]], one
                elif kind == "axiom":
                    axioms.add(called[v["name"]])
    return theorems, axioms


def shorter(text, to, theorems, known, but):
    """Write the text again, with each theorem that is known already as something granted, except those in `but`. Lean's kernel then checks only the rest."""
    with (
        text.open(encoding="utf-8", newline="") as f,
        to.open("w", encoding="utf-8", newline="") as g,
    ):
        for at, line in enumerate(f):
            if at in theorems and theorems[at][1] in known and theorems[at][0] not in but:
                v = json.loads(line)["thm"]
                line = (
                    json.dumps(
                        {"axiom": {"isUnsafe": False, **{k: v[k] for k in ("levelParams", "name", "type")}}},
                        separators=(",", ":"),
                    )
                    + "\n"
                )  # fmt: skip
            g.write(line)


def place(files, more=(), folder="checked"):
    """Where to keep what was done with these programs: another version of one of them, or of this tool, starts from nothing."""
    there = [f if (f := Path(x)).is_file() else f.with_suffix(".exe") for x in files]
    one = mark(
        [version("organum"), *more, *(hashlib.sha256(f.read_bytes()).hexdigest() for f in there)]
    )
    return Path.home() / ".organum" / folder / one


def whole(f):
    """What was written to this file with `write_whole`, or None if it isn't as it was written."""
    try:
        first, _, rest = f.read_text(encoding="utf-8").partition("\n")
    except (OSError, UnicodeDecodeError):
        return None
    return rest if first == hashlib.sha256(rest.encode()).hexdigest() else None


def write_whole(f, rest):
    """Write a file with its own fingerprint in front. If two commands write at once, one of them is lost, and its work is done again the next time."""
    first = hashlib.sha256(rest.encode()).hexdigest()
    new = f.with_name(f"{f.name}-{first[:12]}")
    try:
        f.parent.mkdir(parents=True, exist_ok=True)
        new.write_text(first + "\n" + rest, encoding="utf-8", newline="\n")
        new.replace(f)
    except OSError:
        pass  # without it everything is done again the next time


def known(f):
    """The fingerprints in this file."""
    return {*(whole(f) or "").split()}


def keep(f, more):
    """Add these fingerprints."""
    write_whole(f, "\n".join(sorted({*known(f), *more})))
