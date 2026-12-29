"""Fingerprints of records and challenges, as every program that follows the same rules makes them. How is in Organum's
own scripts/fingerprint.py; this finds what it needs in a project or in a published file."""
import functools, importlib.util, json, re

from .platform import organum
from .project import Problem, run

LONG = re.compile(r"(\w+)_[0-9a-f]{32}", re.ASCII)


@functools.lru_cache(maxsize=None)
def rules():
    spec = importlib.util.spec_from_file_location("organum_fingerprint", organum() / "scripts" / "fingerprint.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def exported(p):
    """What the project declares, in Lean's own export format. Build first."""
    out = run(["lake", "env", "lean", "--run", str(organum() / "scripts" / "Export.lean"), *p.modules()], p.root)
    if out.returncode: raise Problem("could not read the built files:\n" + (out.stderr + out.stdout).strip()[-800:])
    return out.stdout


def of(texts, project):
    """The declarations in these texts, read as work of this project, under its short or its published name."""
    return rules().Data(texts, {project, *([m[1]] if (m := LONG.fullmatch(project)) else [])})


def project(p):
    """The same for a project on this computer, with what it uses of other people."""
    return of([exported(p), *(f.read_text(encoding="utf-8") for f in sorted((p.root / "used").glob("*.data")))], p.name)


def package(bundle, key):
    """The same for a published file, with the files it is built on. Each of those has its own long name in it."""
    from .share import Package      # which is above this file
    import base64
    texts, todo = [bundle["data"]], list(bundle["used"].values())
    while todo:
        b = Package(base64.b64decode(todo.pop())).bundle
        texts.append(b["data"]); todo += b["used"].values()
    return of(texts, key)
