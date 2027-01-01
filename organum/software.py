"""Runs each function linked with `follows` and its Lean definition on the same inputs.

This is a test, not a proof: it shows that the two agree on the inputs tried. The inputs are the recorded
data the link names, the small and awkward cases (empty lists, zeros, ties), then seeded made-up ones."""

import ast
import importlib.util
import json
import os
import random
import re
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace

from . import LINKED, plugins
from .project import HERE, Problem, run

# ---------------------------------------------------------------- values of a type, in Python and in Lean


def supported(t):
    if t["t"] == "?":
        return False
    return all(map(supported, t.get("of", []))) and all(
        supported(f[1]) for f in t.get("fields", [])
    )


def shown(t):
    return t.get("show") or t.get("name") or " ".join([t["t"], *map(shown, t.get("of", []))])


def lean_type(t):
    if t["t"] in ("struct", "enum"):
        return f"({t['name']})"
    return "(" + " ".join([t["t"], *map(lean_type, t.get("of", []))]) + ")"


def make(t, rng, size, scale):
    """A made-up value: numbers as Fraction or int, structures as dicts."""
    k = t["t"]
    if k == "Nat":
        return rng.choice([0, 1, 2, rng.randint(0, 10), rng.randint(0, 1000)])
    if k == "Int":
        return rng.choice([0, 1, -1, rng.randint(-10, 10), rng.randint(-1000, 1000)])
    if k == "Rat":
        if scale == 1:
            return rng.choice(
                [Fraction(0), Fraction(1), Fraction(1, 2)]
                + [Fraction(rng.randint(0, 100), 100)] * 5
            )
        return rng.choice(
            [Fraction(0), Fraction(rng.randint(-10, 10))]
            + [Fraction(rng.randint(-100 * scale, 100 * scale), 100)] * 4
        )
    if k == "Bool":
        return rng.random() < 0.5
    if k == "String":
        return rng.choice(["a", "b", "c", "a", "b", "c", "", "aB 1"])  # few, so that names repeat
    if k in ("List", "Array"):
        return [make(t["of"][0], rng, size, scale) for _ in range(size)]
    if k == "Option":
        return None if rng.random() < 0.3 else make(t["of"][0], rng, size, scale)
    if k == "Prod":
        return tuple(make(x, rng, size, scale) for x in t["of"])
    if k == "enum":
        return rng.choice(t["ctors"])
    if k == "struct":
        return {n: make(x, rng, size, scale) for n, x in t["fields"]}


def term(v, t):
    """The value as a Lean term."""
    k = t["t"]
    if k == "Rat":
        return f"(mkRat ({v.numerator}) {v.denominator})"
    if k in ("Nat", "Int"):
        return f"({v} : {k})"
    if k == "Bool":
        return "true" if v else "false"
    if k == "String":
        return json.dumps(v)
    if k == "List":
        return "[" + ", ".join(term(x, t["of"][0]) for x in v) + "]"
    if k == "Array":
        return "#[" + ", ".join(term(x, t["of"][0]) for x in v) + "]"
    if k == "Option":
        return "none" if v is None else f"(some {term(v, t['of'][0])})"
    if k == "Prod":
        return "(" + ", ".join(term(x, y) for x, y in zip(v, t["of"])) + ")"
    if k == "enum":
        return f"{t['name']}.{v}"
    if k == "struct":
        return f"(⟨{', '.join(term(v[n], x) for n, x in t['fields'])}⟩ : {t['name']})"


def writer(t, depth=0):
    """A Lean function that writes a value of the type as JSON."""
    k, x = t["t"], f"x{depth}"
    sub = lambda u: writer(u, depth + 1)
    if k == "Rat":
        body = f'"\\"" ++ toString {x}.num ++ "/" ++ toString {x}.den ++ "\\""'
    elif k in ("Nat", "Int", "Bool"):
        body = f"toString {x}"
    elif k == "Prop":
        return "(fun b : Bool => toString b)"
    elif k == "String":
        body = f"(Lean.Json.str {x}).compress"
    elif k in ("List", "Array"):
        body = f'"[" ++ ",".intercalate (({x}{".toList" if k == "Array" else ""}).map {sub(t["of"][0])}) ++ "]"'
    elif k == "Option":
        body = f'match {x} with | none => "null" | some y => {sub(t["of"][0])} y'
    elif k == "Prod":
        body = f'"[" ++ {sub(t["of"][0])} {x}.1 ++ "," ++ {sub(t["of"][1])} {x}.2 ++ "]"'
    elif k == "enum":
        body = f"match {x} with " + " ".join(f'| .{c} => "\\"{c}\\""' for c in t["ctors"])
    elif k == "struct":
        body = (
            '"[" ++ ' + ' ++ "," ++ '.join(f"{sub(u)} {x}.{n}" for n, u in t["fields"]) + ' ++ "]"'
        )
    return f"(fun {x} : {lean_type(t)} => {body})"


def read(j, t):
    """What `writer` wrote, as `make` gives it."""
    k = t["t"]
    if k == "Rat":
        return Fraction(j)
    if k in ("List", "Array"):
        return [read(x, t["of"][0]) for x in j]
    if k == "Option":
        return None if j is None else read(j, t["of"][0])
    if k == "Prod":
        return tuple(read(x, u) for x, u in zip(j, t["of"]))
    if k == "struct":
        return {n: read(x, u) for x, (n, u) in zip(j, t["fields"])}
    return j


def hand(v, exact):
    """The value as the Python function gets it: floats (or Fractions), and structures with named fields."""
    if isinstance(v, Fraction):
        return v if exact else float(v)
    if isinstance(v, list):
        return [hand(x, exact) for x in v]
    if isinstance(v, tuple):
        return tuple(hand(x, exact) for x in v)
    if isinstance(v, dict):
        return SimpleNamespace(**{n: hand(x, exact) for n, x in v.items()})
    return v


def same(py, v, t, tol):
    """Whether what Python gave is Lean's answer, numbers to within tol."""
    k = t["t"]
    if hasattr(py, "tolist"):
        py = py.tolist()  # numpy
    try:
        if k in ("Rat", "Nat", "Int"):
            if isinstance(py, bool):
                return False
            return abs(Fraction(py) - v) <= Fraction(tol) * max(1, abs(v))
        if k in ("Bool", "Prop"):
            return isinstance(py, (bool, int)) and bool(py) == v
        if k in ("List", "Array"):
            return len(py) == len(v) and all(same(a, b, t["of"][0], tol) for a, b in zip(py, v))
        if k == "Option":
            return (py is None) == (v is None) and (v is None or same(py, v, t["of"][0], tol))
        if k == "Prod":
            return len(py) == len(v) and all(same(a, b, u, tol) for a, b, u in zip(py, v, t["of"]))
        if k == "struct":
            get = (lambda n: py[n]) if isinstance(py, dict) else (lambda n: getattr(py, n))
            return all(same(get(n), v[n], u, tol) for n, u in t["fields"])
        return py == v
    except (TypeError, ValueError, OverflowError, KeyError, AttributeError):
        return False  # NaN, infinity, a missing field, the wrong kind of value


# ---------------------------------------------------------------- running both sides


def load(p):
    """Import the project's software; `follows` fills LINKED. Returns the functions left unlinked."""
    LINKED.clear()
    sys.path.insert(0, str(p.root))
    loose, here = [], os.getcwd()
    os.chdir(p.root)
    try:
        for f in p.software:
            path = p.root / f
            if not path.is_file():
                raise Problem(f"organum.toml: no software file {f}")
            before = len(LINKED)
            spec = importlib.util.spec_from_file_location(
                "organum_software_" + re.sub(r"\W", "_", f), path
            )
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            try:
                spec.loader.exec_module(mod)
            except Exception as e:
                raise Problem(f"{f} could not be loaded: {type(e).__name__}: {e}")
            linked = {l["f"].__name__ for l in LINKED[before:]}
            for l in LINKED[before:]:
                l["file"] = f
            loose += [
                f"{f}: {n.name}"
                for n in ast.parse(path.read_text(encoding="utf-8")).body
                if isinstance(n, ast.FunctionDef) and n.name not in linked
            ]
    finally:
        os.chdir(here)
    for l in p.links:  # software in another language, named in organum.toml
        if not l.get("lean") or not l.get("run"):
            raise Problem("organum.toml: a [[follows]] entry needs `lean` and `run`")
        data = [l["data"]] if isinstance(l.get("data"), str) else l.get("data", [])
        LINKED.append(
            {
                "lean": l["lean"],
                "run": l["run"],
                "data": [tuple(x) if isinstance(x, list) else x for x in data],
                "when": None,
                "tol": l.get("tol", 1e-9),
                "cases": l.get("cases", 200),
                "exact": False,
            }
        )
    return loose


def lean_run(p, lines, mods):
    """Evaluate `lines` (each prints one `@@i json`) and return the results by i."""
    src = (
        "import Lean.Data.Json\n"
        + "".join(f"import {m}\n" for m in mods)
        + f"set_option maxRecDepth 100000\nopen Organum Organum.{p.name}\n"
        + "\n".join(lines)
        + "\n"
    )
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Follow.lean"
        f.write_text(src, encoding="utf-8", newline="\n")
        out = run(["lake", "env", "lean", str(f)], p.root)
    got = {int(m[1]): json.loads(m[2]) for m in re.finditer(r"@@(\d+) (.*)", out.stdout)}
    if len(got) < len(lines):
        said = (out.stdout + out.stderr).replace(str(f) + ":", "line ").splitlines()
        first = next((i for i, l in enumerate(said) if "error" in l and "@@" not in l), 0)
        raise Problem(
            "Lean could not run it:\n" + "\n".join("  " + l[:200] for l in said[first : first + 8])
        )
    return got


def inputs(l, args, recorded, seed):
    """The inputs to try: recorded ones, then sizes 0, 0, 1, 1, 2, ... that `when` lets through."""
    tried = [(True, x) for x in recorded]
    rng, kept = random.Random(seed), 0
    for i in range(20 * l["cases"]):
        if kept == l["cases"]:
            break
        size = i // 2 if i < 8 else rng.randint(0, 12)
        x = [make(t, rng, size, (1, 10, 1000)[i % 3]) for t in args]
        if l["when"] is None or l["when"](*[hand(v, l["exact"]) for v in x]):
            tried.append((False, x))
            kept += 1
    return tried, kept


def compare(p, index):
    """One result per link: a dict with `ok`, `text` and, when they differ, `why`."""
    words = {e["name"]: e for e in index if e["kind"] == "word"}
    full = [
        next(
            (
                c
                for c in (l["lean"], f"Organum.{p.name}.{l['lean']}", f"Organum.{l['lean']}")
                if c in words
            ),
            None,
        )
        for l in LINKED
    ]
    linked = [n for n in full if n]
    types = (
        {t["name"]: t for t in p.lean_json(HERE / "Types.lean", *p.modules(), "--", *linked)}
        if linked
        else {}
    )
    out = []
    for n, (l, name) in enumerate(zip(LINKED, full)):
        label = (
            f"{l['run']}: it and {l['lean']}"
            if "run" in l
            else f"{l['file']}: {l['f'].__name__} and {l['lean']}"
        )

        def fail(why):
            out.append({"ok": False, "text": label, "why": why})

        if name is None:
            fail(f"no Lean definition {l['lean']} in this project")
            continue
        w = words[name] | types[name]
        if not w.get("args") or not all(map(supported, w["args"])) or not supported(w["result"]):
            bad = [
                shown(t)
                for t in [*w.get("args", []), w.get("result", {"t": "?", "show": "its type"})]
                if not supported(t)
            ]
            fail(
                "cannot make inputs of type "
                + (", ".join(bad) or "with implicit arguments")
                + "; link a definition over plain data"
            )
            continue
        args, result = w["args"], w["result"]
        exprs = [x if isinstance(x, tuple) else (x,) for x in l["data"]]
        try:
            if any(len(x) != len(args) for x in exprs):
                raise Problem(f"`data` needs {len(args)} expressions for each input")
            flat = [(e, t) for x in exprs for e, t in zip(x, args)]
            got = (
                lean_run(
                    p,
                    [
                        f'#eval IO.println ("@@{i} " ++ {writer(t)} ({e}))'
                        for i, (e, t) in enumerate(flat)
                    ],
                    [*p.modules()],
                )
                if flat
                else {}
            )
            vals = [read(got[i], t) for i, (_, t) in enumerate(flat)]
            recorded = [vals[i : i + len(args)] for i in range(0, len(vals), len(args))]
            tried, made = inputs(l, args, recorded, n)
            if not tried:
                raise Problem("`when` lets no input through")
            call = lambda x: (
                f"{name} " + " ".join(f"({term(v, t)} : {lean_type(t)})" for v, t in zip(x, args))
            )
            lean = {}
            write_result = writer(result)
            prop = result["t"] == "Prop"
            given = lambda i, rec, x: (
                f"{name} " + " ".join(f"({e})" for e in exprs[i]) if rec else call(x)
            )
            lean = lean_run(
                p,
                [
                    f'#eval IO.println ("@@{i} " ++ {write_result} ({"decide (" if prop else ""}{given(i, rec, x)}{")" if prop else ""}))'
                    for i, (rec, x) in enumerate(tried)
                ],
                [w["module"], *([] if not exprs else [m for m in p.modules() if m != w["module"]])],
            )
            theirs = (
                plugins.answers(p, l["run"], [[hand(v, False) for v in x] for _, x in tried])
                if "run" in l
                else None
            )
        except Problem as e:
            fail(str(e))
            continue
        wrong = None
        for i, (rec, x) in enumerate(tried):
            want, given_py = read(lean[i], result), [hand(v, l["exact"]) for v in x]
            try:
                py = theirs[i] if theirs else l["f"](*given_py)
            except Exception as e:
                py = e
            if isinstance(py, Exception) or not same(py, want, result, l["tol"]):
                if wrong is None or len(repr(x)) < len(repr(wrong[1])):
                    wrong = (rec and exprs[i], x, py, want)
        if wrong:
            rec, x, py, want = wrong
            what = " ".join(rec) if rec else ", ".join(short(hand(v, l["exact"])) for v in x)
            says = (
                f"raises {type(py).__name__}: {py}"
                if isinstance(py, Exception)
                else f"gives {short(py)}"
            )
            fail(
                f"on {what}, {'it' if theirs else 'Python'} {says}, Lean says {short(hand(want, l['exact']))}"
            )
        else:
            some = " (`when` lets few through)" if made < l["cases"] else ""
            out.append(
                {
                    "ok": True,
                    "text": label,
                    "tried": f"{len(recorded)} recorded and {made} made-up inputs{some}",
                }
            )
    return out


def short(v):
    s = repr(v).replace("namespace(", "(")
    return s if len(s) < 160 else s[:150] + " ..."
