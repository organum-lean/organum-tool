"""Fingerprints of records and challenges, as every program that follows the same rules makes them. How is in Organum's
own scripts/fingerprint.py; this finds what it needs in a project or in a published file."""

import functools
import importlib.util
import re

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


def project(p):
    """The same for a project on this computer, with what it uses of other people. `library` is that together with Organum's own words, as this
    project has them. A shared fingerprint has those by name only, so this is what tells that the meaning of one changed."""
    texts = [
        exported(p),
        *(f.read_text(encoding="utf-8") for f in sorted((p.root / "used").glob("*.data"))),
    ]
    tag, there = p.opened or p.submitter, library(p)
    data = of(texts, p.name, tag)
    data.library = of([*texts, exported(p, there)], p.name, tag) if there else data
    return data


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
