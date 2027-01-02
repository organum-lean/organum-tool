"""Puts a checked project into Organum's own form (one flat file per module, records named by hash) in a
copy of Organum, and runs Organum's own checks on it there. Nothing leaves the machine.

The shared library isn't open yet, so no command does this: python -m organum.push [--show 3,5|all]"""

import contextlib
import datetime
import importlib.util
import io
import json
import os
import re
import shutil
import stat
import subprocess
import sys
from types import SimpleNamespace

from .platform import Log, describe, files_hash, organum
from .project import Problem, build, run, write

REASON = "reason-given-for-retraction-"
ORGANUM = os.environ.get("ORGANUM_GIT", "https://github.com/organum-lean/Organum")


def flat(p, module):
    """Results.Raw.Spring in project Ponds becomes PondsResultsRawSpring."""
    parts = module.split(".")
    return "".join(
        x[0].upper() + x[1:] for x in (parts if parts[0] == p.name else [p.name, *parts])
    )


def entry(text, name, renamed, p, day):
    """A project file as an Organum entry."""
    text = re.sub(
        r"(?m)^import (\S+)",
        lambda m: f"import Organum.{renamed[m[1]]}" if m[1] in renamed else m[0],
        text,
    )
    text = re.sub(r"(?m)^(import \S+)[ \t]+(--.*)$", r"\1\n\2", text)  # Organum wants imports bare
    text = re.sub(r'entered := "[\d-]*"', f'entered := "{day}"', text)
    # Organum takes only the route `manual` from a person; where the data came from is kept beside it
    text = re.sub(
        r'route := "((?:[^"\\]|\\.)*)"',
        lambda m: (
            m[0]
            if m[1] == "manual"
            else 'route := "manual" /- ' + m[1].replace("-/", "- /").replace("/-", "/ -") + " -/"
        ),
        text,
    )
    return (
        text.rstrip()
        + f"""

/-- how this file came in. -/
def Organum.{name}_intake : Organum.Intake :=
  {{ source := "none", entered := "{day}", route := "manual", submitter := "{p.submitter}" }}
"""
    )


def forced(f, path, _):
    os.chmod(path, stat.S_IWRITE)
    f(path)  # Git marks files read-only on Windows


def git(cwd, *a):
    out = run(["git", *a], cwd)
    if out.returncode:
        raise Problem(f"git {a[0]} failed: {out.stderr.strip()}")
    return out.stdout.strip()


def gate(box, *args, **env):
    """Organum's own checker, from the copy of Organum."""
    out = run(
        [sys.executable, "scripts/check.py", *args],
        box,
        env={**os.environ, "PYTHONUTF8": "1", **env},
    )
    return [
        l.removeprefix("::error::") for l in out.stdout.splitlines() if l.startswith("::error::")
    ] or ([out.stderr.strip()] if out.returncode else [])


def prepare(p, steps_lean, number, wrong=()):
    """Returns (folder, files, errors). `wrong` are the records in it that were retracted, each with the reason."""
    box = p.root / ".organum" / "outbox"
    if box.exists():
        shutil.rmtree(box, onexc=forced) if sys.version_info >= (3, 12) else shutil.rmtree(
            box, onerror=forced
        )
    box.parent.mkdir(exist_ok=True)
    git(p.root, "clone", "-q", "--depth", "1", ORGANUM, str(box))
    base = git(box, "rev-parse", "HEAD")
    git(box, "switch", "-qc", f"{p.name.lower()}-{number}")
    day = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    mods = p.modules()
    renamed = {m: flat(p, m) for m in mods}
    names = {}
    for m, f in mods.items():
        names[f"Organum/{renamed[m]}.lean"] = f.relative_to(p.root).as_posix()
        write(
            box / "Organum" / f"{renamed[m]}.lean",
            entry(f.read_text(encoding="utf-8"), renamed[m], renamed, p, day),
        )
    log = f"{p.name}Log{number}"
    if (
        steps_lean and not (box / "Organum" / "Platform.lean").is_file()
    ):  # the platform's own words, until Organum has them
        text = re.sub(
            r'entered := "[^"]*"',
            f'entered := "{day}"',
            (organum() / "Organum" / "Platform.lean").read_text(encoding="utf-8"),
        )
        write(
            box / "Organum" / "Platform.lean",
            re.sub(r'submitter := "[^"]*"', f'submitter := "{p.submitter}"', text),
        )
        names["Organum/Platform.lean"] = "the platform's own rules"
    if steps_lean:
        write(
            box / "Organum" / f"{log}.lean",
            entry(
                f"""import Organum.Platform

namespace Organum.{p.name}
open Organum.Platform

/-- steps of the work on {p.name}, picked by its author. -/
def logUpTo{number} : Record (List Step) :=
  {{ value := (
{steps_lean}),
    intake := {{ source := "none", entered := "{day}", route := "manual", submitter := "{p.submitter}" }} }}

end Organum.{p.name}
""",
                log,
                {},
                p,
                day,
            ),
        )
    if steps_lean:
        names[f"Organum/{log}.lean"] = "the steps you picked"

    if wrong:  # in Organum's own form, so that every certificate that lists the record shows it
        here = f"{p.name}Retractions{number}"
        home = {
            n: next(
                m
                for m, f in mods.items()
                if re.search(
                    rf"(?m)^def {re.escape(n.rsplit('.', 1)[-1])}\s*:",
                    f.read_text(encoding="utf-8"),
                )
            )
            for n, _ in wrong
        }
        more = (
            f', who := "{p.submitter}", day := "{day}"'
            if "  who " in (box / "Organum" / "Core.lean").read_text(encoding="utf-8")
            else ""
        )  # Organum before Dec 29, 2026 didn't ask
        body = "\n".join(
            f"""/-- a record that turned out wrong. -/
def retraction{number}_{i} : Retraction :=
  {{ record := "{n.removeprefix("Organum.")}", reason := "{REASON}{i}"{more} }}
"""
            for i, (n, _) in enumerate(wrong, 1)
        )
        write(
            box / "Organum" / f"{here}.lean",
            entry(
                "\n".join(
                    ["import Organum.Core", *(f"import {m}" for m in sorted(set(home.values())))]
                )
                + f"\n\nnamespace Organum.{p.name}\n\n{body}\nend Organum.{p.name}\n",
                here,
                renamed,
                p,
                day,
            ),
        )
        names[f"Organum/{here}.lean"] = "what you retracted"

    def local(errors):
        out = []
        for e in errors:
            for a, b in names.items():
                e = e.replace(a, b)
            out.append(e)
        return out

    errors = gate(box, "text")
    if errors:
        return box, names, local(errors)
    build(box)
    name_records(box, names, f"Organum/{log}.lean")
    if wrong:  # only now, since a reason may hold the name of a record as an ordinary word
        f = box / "Organum" / f"{here}.lean"
        write(
            f,
            re.sub(
                rf'"{REASON}(\d+)"',
                lambda m: json.dumps(wrong[int(m[1]) - 1][1], ensure_ascii=False),
                f.read_text(encoding="utf-8"),
            ),
        )
    build(box)
    git(box, "add", "-A")
    git(
        box,
        "-c",
        f"user.name={p.who}",
        "-c",
        f"user.email={p.submitter}@organum.invalid",
        "commit",
        "-qm",
        f"Add {p.name}",
    )
    return box, names, local(gate(box, "check", BASE_SHA=base, PR_AUTHOR=p.submitter))


def name_records(box, names, log):
    """Give every new record its hash name, by Organum's own rule, in all the files that use it."""
    spec = importlib.util.spec_from_file_location("organum_check", box / "scripts" / "check.py")
    check = importlib.util.module_from_spec(spec)
    here = os.getcwd()
    os.chdir(box)
    try:
        spec.loader.exec_module(check)
        check.subprocess = SimpleNamespace(
            run=lambda *a, **k: subprocess.run(*a, **{**k, "encoding": "utf-8"})
        )  # Windows
        texts = {f: open(f, encoding="utf-8").read() for f in names}
        given, made = [], set()
        while True:  # one at a time, since a record's name follows from what is built, which holds the names of those before it
            if hasattr(check, "exported"):
                check.exported.cache_clear()
            said = io.StringIO()
            try:
                with contextlib.redirect_stdout(said):
                    es = (
                        check.entries()
                    )  # a file's entries come after those of the files it imports
            except SystemExit:
                raise Problem(said.getvalue().strip())
            e = next(
                (
                    e
                    for e in es
                    if e.get("kind") == "record"
                    and check.path_of(e) in texts
                    and check.short(e) != check.record_name(e)
                ),
                None,
            )
            if not e:
                break
            new, old = check.record_name(e), check.short(e)
            if old in made:
                raise Problem(
                    f"the words above a record hold the record's own name ({old}), which Organum makes from those words. Take it out of them"
                )
            made.add(new)
            before, name = dict(texts), re.compile(rf"(?<![\w.'])((?:\w+\.)*){old}(?![\w'@])")
            for g, t in before.items():
                parts = re.split(
                    r'("(?:\\.|[^"\\])*"|/-.*?-/|--[^\n]*)', t, flags=re.S
                )  # every second one is a comment or in quotes, where the short name may be an ordinary word
                texts[g] = "".join(
                    name.sub(
                        lambda m: (
                            m[1] + new
                            if e["name"].endswith("." + m[1] + old) and (m[1] or not i % 2)
                            else m[0]
                        ),
                        x,
                    )
                    for i, x in enumerate(parts)
                )
                write(g, texts[g])
            if texts == before:
                raise Problem(
                    f"{e['name']} can't be given the name Organum makes for it: it isn't in the files by that name"
                )
            given.append(f"* `{old}@...` in the log is `{e['name'].removesuffix(old) + new}`")
            build(box)
        if given and log in texts:
            write(
                log,
                texts[log]
                + "\n/-! The names of the records here:\n\n"
                + "\n".join(given)
                + "\n-/\n",
            )
    finally:
        os.chdir(here)


def main(show=""):
    from . import page, share
    from .project import Project, find_lean
    from .template import example

    find_lean()
    p = Project()
    log = Log(p)
    n, public = len(log.steps), set(log.ask()["published"])
    acts = [next(iter(s["did"].items())) for s in log.steps]
    used = next((v["records"] for k, v in reversed(acts) if k == "check"), [])
    out = {
        *used,
        *(i for k, v in acts if k == "publish" for i in v["records"]),
    }  # records public after this push
    told = {i for i, (k, v) in enumerate(acts) if k == "retract" and v["id"] in out}
    picked = set(range(n)) if show == "all" else {int(x) for x in re.findall(r"\d+", show or "")}
    shown = sorted((picked | told) - public)
    answer = log.ask(
        {"publish": {"files": files_hash(p), "records": used, "shown": shown}}
    )  # nothing is kept
    if example(p):
        raise Problem(
            "the frog example of a new project is still here, and it isn't your work. Take it out with `organum withdraw --example`, then `organum check`"
        )
    if p.mathlib:
        raise Problem(
            "this project uses Mathlib, and Organum's own repository takes only work on plain Lean. `organum publish` can"
        )
    if share.used(p):
        raise Problem(
            "this project uses what others published, and Organum's own repository can't take that yet. `organum publish` can"
        )
    print("Preparing a push and running Organum's own checks on it ...", flush=True)
    where = {
        r["id"]: r["name"]
        for r in (
            json.loads(p.last_check.read_text(encoding="utf-8"))["records"]
            if p.last_check.is_file()
            else []
        )
    }
    wrong = [
        (where[v["id"]], v["reason"])
        for i, (k, v) in enumerate(acts)
        if i in told and v["id"] in where
    ]
    box, names, errors = prepare(p, answer["lean"] if shown else "", n, wrong)
    if errors:
        print(
            f"✗ Organum would refuse it ({len(errors)} problems):\n"
            + "\n".join("  " + e for e in errors[:30])
        )
        return 1
    print(f"✓ Organum's checks pass. A push would publish {len(names)} files:")
    for f, source in list(names.items())[:12]:
        print(f"  {source}")
    if len(names) > 12:
        print(f"  and {len(names) - 12} more")
    if shown:
        print(
            "with these steps of your log:\n"
            + "\n".join(f"  {i:4} {describe(log.steps[i])}" for i in shown)
        )
    else:
        print(
            "and nothing from your log. `organum show log` lists its steps; pick any to add with --show 3,5."
        )
    print(f"Read this first: {page.make(p, files_hash(p)).relative_to(p.root).as_posix()}")
    print(
        f"They are in {box.relative_to(p.root).as_posix()}/Organum. Nothing was sent: contributions to Organum are not open yet."
    )


if __name__ == "__main__":
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", errors="replace")
    try:
        sys.exit(main(sys.argv[2] if sys.argv[1:2] == ["--show"] and sys.argv[2:] else "") or 0)
    except Problem as e:
        print(f"✗ {e}", file=sys.stderr)
        sys.exit(1)
