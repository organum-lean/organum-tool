"""Fingerprints of records and challenges, as every program that follows the same rules makes them. How is in Organum's
own scripts/fingerprint.py; this finds what it needs in a project or in a published file."""

import functools
import hashlib
import importlib.util
import json
import re

from . import checked
from .platform import organum
from .project import Problem, run

LONG = re.compile(r"(\w+)_[0-9a-f]{32}", re.ASCII)


@functools.lru_cache(maxsize=None)
def rules():
    spec = importlib.util.spec_from_file_location(
        "organum_fingerprint", organum() / "scripts" / "fingerprint.py"
    )
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def exported(p, modules=None):
    """What the project declares, or what these modules do, in Lean's own export format. Build first."""
    out = run(
        [
            "lake",
            "env",
            "lean",
            "--run",
            str(organum() / "scripts" / "Export.lean"),
            *(modules or p.modules()),
        ],
        p.root,
    )
    if out.returncode:
        raise Problem(
            "could not read the built files:\n" + (out.stderr + out.stdout).strip()[-800:]
        )
    return out.stdout


def of(texts, project, tag):
    """The declarations in these texts, read as work of this project, under its short or its published name. `tag` is its maker's."""
    return rules().Data(texts, {project, *([m[1]] if (m := LONG.fullmatch(project)) else [])}, tag)


def project(p, quick=False):
    """The same for a project on this computer, with what it uses of other people. `library` is that together with Organum's own words, as this
    project has them. A shared fingerprint has those by name only, so this is what tells that the meaning of one changed.
    If `quick`, what was read before from a file that is still the same isn't read again. `organum check` and what is published never use that."""
    if quick:
        return again(p)
    texts = [
        exported(p),
        *(f.read_text(encoding="utf-8") for f in sorted((p.root / "used").glob("*.data"))),
    ]
    tag, there = p.opened or p.submitter, library(p)
    data = of(texts, p.name, tag)
    data.library = of([*texts, exported(p, there)], p.name, tag) if there else data
    return data


def again(p):
    """`project`, from what was read before where no file changed. That is kept beside the tool and never in a project."""
    own, tag, there = {p.name}, p.opened or p.submitter, [*library(p)]
    out, data = of([], p.name, tag), of([], p.name, tag)
    organum_ = organum() / "scripts"
    f = checked.place(
        [
            organum_ / "Export.lean",
            organum_ / "fingerprint.py",
            __file__,
            p.root / "lean-toolchain",
        ],
        [str(p.root), sorted(own), tag],
        "prints",
    )
    now = {m: compiled(p, m) for m in [*p.modules(), *there]}
    for u in sorted((p.root / "used").glob("*.data")):
        now[u.name] = hashlib.sha256(u.read_bytes()).hexdigest()
    try:
        kept = json.loads(checked.whole(f) or "[]")
    except ValueError:
        kept = []
    parts = [x for x in kept if all(now.get(m) == h for m, h in x["of"].items())]
    done = {m for x in parts for m in x["of"]}
    for some in ([*p.modules()], there, *([u] for u in now if u.endswith(".data"))):
        if not (left := [m for m in some if m not in done]):
            continue
        text = (
            (p.root / "used" / left[0]).read_text(encoding="utf-8")
            if left[0].endswith(".data")
            else exported(p, left)
        )
        parts.append({"of": {m: now[m] for m in left}, **packed(of([text], p.name, tag))})
    if len(parts) != len(kept) or parts != kept:
        checked.write_whole(
            f, json.dumps([x for x in parts if None not in x["of"].values()], ensure_ascii=False)
        )
    for x in parts:
        unpacked(x, out)
        if not {*x["of"]} & {*there}:
            unpacked(x, data)
    data.library = out if there else data
    return data


def compiled(p, module):
    """The fingerprint of a compiled module of the project or of Organum's library, or None if it isn't there."""
    for home in (p.root, p.root / ".lake" / "packages" / "organum"):
        f = home / ".lake" / "build" / "lib" / "lean" / (module.replace(".", "/") + ".olean")
        if f.is_file():
            files = sorted(f.parent.glob(f"{f.stem}.olean*"))
            return hashlib.sha256(
                b"".join(hashlib.sha256(x.read_bytes()).digest() for x in files)
            ).hexdigest()


def packed(data):
    """Declarations as JSON, with each name written once."""
    names = {}
    n = lambda x: names.setdefault(x, len(names))
    decls = [
        [n(k), d["record"], d["said"], *([n(x) for x in d[w]] if w in d else None for w in ("uses", "type"))]
        for k, d in data.decls.items()
    ]  # fmt: skip
    home = [[n(k), n(v)] for k, v in data.home.items()]
    return {"decls": decls, "home": home, "names": [*names]}


def unpacked(x, data):
    """Put such declarations back."""
    names = [tuple(n) for n in x["names"]]
    for k, record, said, uses, type_ in x["decls"]:
        d = {"record": record, "said": said, "uses": {names[i] for i in uses}}
        data.decls[names[k]] = d if type_ is None else {**d, "type": {names[i] for i in type_}}
    data.home.update((names[k], names[v]) for k, v in x["home"])


def library(p):
    """The modules of Organum's own library that the project stands on, each with its file."""
    home, out = p.root / ".lake" / "packages" / "organum", {}
    todo = [
        f
        for folder in (*p.lean, "Used")
        for f in [*(p.root / folder).rglob("*.lean"), p.root / f"{folder}.lean"]
        if f.is_file()
    ]
    while todo:
        for m in re.findall(
            r"(?m)^(?:public )?import (Organum(?:\.\w+)+)", todo.pop().read_text(encoding="utf-8")
        ):
            f = home / (m.replace(".", "/") + ".lean")
            if m not in out and f.is_file():
                out[m] = f
                todo.append(f)
    return out


def borrowed(p, data, name):
    """The words of Organum's own library that something is made of, each with its Lean, for a person to read. The Core's are left out: they say
    what a record is."""
    seen, todo, out = set(), [tuple(name.split("."))], {}
    while todo:
        n = data.library.home.get(n := todo.pop(), n)
        if n in seen or n not in data.library.decls:
            continue
        seen.add(n)
        todo += data.library.decls[n]["uses"]
    names = {".".join(map(str, n)) for n in seen if n not in data.decls}
    for m, f in library(p).items():
        if m == "Organum.Core":
            continue
        for part in re.split(r"(?m)^(?=/--)", f.read_text(encoding="utf-8")):
            said = re.match(
                r"(?s)/--.*?-/\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|structure|inductive|class)\s+([\w.]+)",
                part,
            )
            if said and (
                full := next((n for n in names if n == said[1] or n.endswith("." + said[1])), None)
            ):
                out[full] = re.split(r"\n\s*\n(?=\S)|\nend ", part)[0].rstrip()
    return out


def package(bundle, on, key):
    """The same for a published file, with the files it is built on. Each of those has its own long name in it."""
    return of([bundle["data"], *(u.bundle["data"] for u in on)], key, key.rpartition("_")[2])


def stated(data, name, theorem):
    """The fingerprint by which a notice names this definition, or this proved statement."""
    return data.statement(name) if theorem else data.definition(name)
