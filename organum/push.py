"""Puts a checked project into Organum's own form (one flat file per module, records named by hash) in a
copy of Organum, and runs Organum's own checks on it there. Nothing leaves the machine."""
import contextlib, datetime, importlib.util, io, json, os, re, shutil, stat, subprocess, sys
from types import SimpleNamespace

from . import trust
from .platform import organum
from .project import Problem, build, run, write

REASON = "reason-given-for-retraction-"
ORGANUM = os.environ.get("ORGANUM_GIT", "https://github.com/organum-lean/Organum")


def flat(p, module):
    """Results.Raw.Spring in project Ponds becomes PondsResultsRawSpring."""
    parts = module.split(".")
    return "".join(x[0].upper() + x[1:] for x in (parts if parts[0] == p.name else [p.name, *parts]))


def entry(text, name, renamed, p, day):
    """A project file as an Organum entry."""
    text = re.sub(r"(?m)^import (\S+)", lambda m: f"import Organum.{renamed[m[1]]}" if m[1] in renamed else m[0], text)
    text = re.sub(r"(?m)^(import \S+)[ \t]+(--.*)$", r"\1\n\2", text)      # Organum wants imports bare
    text = re.sub(r'entered := "[\d-]*"', f'entered := "{day}"', text)
    # Organum takes only the route `manual` from a person; where the data came from is kept beside it
    text = re.sub(r'route := "((?:[^"\\]|\\.)*)"', lambda m: m[0] if m[1] == "manual" else
                  'route := "manual" /- ' + m[1].replace("-/", "- /").replace("/-", "/ -") + " -/", text)
    text = text.replace(f'submitter := "{p.submitter}"', f'submitter := "{p.signs}"')
    return text.rstrip() + f"""

/-- how this file came in. -/
def Organum.{name}_intake : Organum.Intake :=
  {{ source := "none", entered := "{day}", route := "manual", submitter := "{p.signs}" }}
"""


def forced(f, path, _):
    os.chmod(path, stat.S_IWRITE); f(path)      # Git marks files read-only on Windows


def git(cwd, *a):
    out = run(["git", *a], cwd)
    if out.returncode: raise Problem(f"git {a[0]} failed: {out.stderr.strip()}")
    return out.stdout.strip()


def gate(box, *args, **env):
    """Organum's own checker, from the copy of Organum."""
    out = run([sys.executable, "scripts/check.py", *args], box, env={**os.environ, "PYTHONUTF8": "1", **env})
    return [l.removeprefix("::error::") for l in out.stdout.splitlines() if l.startswith("::error::")] or \
        ([out.stderr.strip()] if out.returncode else [])


def prepare(p, steps_lean, number, wrong=()):
    """Returns (folder, files, errors). `wrong` are the records in it that were retracted, each with the reason."""
    box = p.root / ".organum" / "outbox"
    if box.exists(): shutil.rmtree(box, onexc=forced) if sys.version_info >= (3, 12) else shutil.rmtree(box, onerror=forced)
    box.parent.mkdir(exist_ok=True)
    git(p.root, "clone", "-q", "--depth", "1", ORGANUM, str(box))
    base = git(box, "rev-parse", "HEAD")
    by_number = "PR_AUTHOR_ID" in (box / "scripts" / "check.py").read_text(encoding="utf-8")
    if by_number and not trust.GITHUB.fullmatch(p.submitter): raise Problem("organum.toml: `submitter` must be your GitHub account's tag, since Organum is on GitHub now. `organum who YOUR_NAME` finds it. Then run `organum record` and `organum check`")
    p.signs = p.submitter if by_number else p.who      # Organum's check still went by names before it went by numbers
    git(box, "switch", "-qc", f"{p.name.lower()}-{number}")
    day = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    mods = p.modules()
    renamed = {m: flat(p, m) for m in mods}
    names = {}
    for m, f in mods.items():
        there = box / "Organum" / f"{renamed[m]}.lean"
        kept = re.search(r'_intake : (?:Organum\.)?Intake :=\s*\{ [^}]*entered := "([\d-]+)"', there.read_text(encoding="utf-8")) if there.is_file() else None
        names[f"Organum/{renamed[m]}.lean"] = f.relative_to(p.root).as_posix()
        write(there, entry(f.read_text(encoding="utf-8"), renamed[m], renamed, p, kept[1] if kept else day))      # one that is there already keeps its day
    log = f"{p.name}Log{number}"
    if steps_lean and not (box / "Organum" / "Platform.lean").is_file():     # the platform's own words, until Organum has them
        text = re.sub(r'entered := "[^"]*"', f'entered := "{day}"', (organum() / "Organum" / "Platform.lean").read_text(encoding="utf-8"))
        write(box / "Organum" / "Platform.lean", re.sub(r'submitter := "[^"]*"', f'submitter := "{p.signs}"', text))
        names["Organum/Platform.lean"] = "the platform's own rules"
    if steps_lean: write(box / "Organum" / f"{log}.lean", entry(f"""import Organum.Platform

namespace Organum.{p.name}
open Organum.Platform

/-- steps of the work on {p.name}, picked by its author. -/
def logUpTo{number} : Record (List Step) :=
  {{ value := (
{steps_lean}),
    intake := {{ source := "none", entered := "{day}", route := "manual", submitter := "{p.submitter}" }} }}

end Organum.{p.name}
""", log, {}, p, day))
    if steps_lean: names[f"Organum/{log}.lean"] = "the steps you picked"

    if wrong:       # in Organum's own form, so that every certificate that lists the record shows it
        here = f"{p.name}Retractions{number}"
        home = {n: next(m for m, f in mods.items() if re.search(rf"(?m)^def {re.escape(n.rsplit('.', 1)[-1])}\s*:", f.read_text(encoding="utf-8"))) for n, _ in wrong}
        body = "\n".join(f"""/-- a record that turned out wrong. -/
def retraction{number}_{i} : Retraction :=
  {{ record := "{n.removeprefix('Organum.')}", reason := "{REASON}{i}" }}
""" for i, (n, _) in enumerate(wrong, 1))
        write(box / "Organum" / f"{here}.lean", entry("\n".join(["import Organum.Core", *(f"import {m}" for m in sorted(set(home.values())))])
              + f"\n\nnamespace Organum.{p.name}\n\n{body}\nend Organum.{p.name}\n", here, renamed, p, day))
        names[f"Organum/{here}.lean"] = "what you retracted"

    def local(errors):
        out = []
        for e in errors:
            for a, b in names.items(): e = e.replace(a, b)
            out.append(e)
        return out

    errors = gate(box, "text")
    if errors: return box, names, local(errors)
    build(box)
    name_records(box, names, f"Organum/{log}.lean")
    if wrong:       # only now, since a reason may hold the name of a record as an ordinary word
        f = box / "Organum" / f"{here}.lean"
        write(f, re.sub(rf'"{REASON}(\d+)"', lambda m: json.dumps(wrong[int(m[1]) - 1][1], ensure_ascii=False), f.read_text(encoding="utf-8")))
    build(box)
    git(box, "add", "-A")
    now = dict(reversed(l.split("\t", 1)) for l in git(box, "diff", "--cached", "--name-status", "--no-renames").splitlines())
    if changed := [names.get(f, f) for f, s in now.items() if s != "A"]:
        return box, names, [f"{f} is in Organum already, and is different here. Put what is new in a file of its own, with names of its own, and leave this one as it was" for f in changed]
    names = {f: s for f, s in names.items() if f in now}      # the rest is there already
    if not names: return box, names, []
    git(box, "-c", f"user.name={p.who}", "-c", f"user.email={mail(p)}@users.noreply.github.com", "commit", "-qm", f"Add {p.name}")
    return box, names, local(gate(box, "check", BASE_SHA=base, PR_AUTHOR=p.who, PR_AUTHOR_ID=p.submitter.removeprefix("github:")))


def mail(p):
    """The address GitHub knows an account by without showing theirs."""
    return (p.submitter.removeprefix("github:") + "+" if trust.GITHUB.fullmatch(p.submitter) else "") + re.sub(r"[^\w.-]+", "-", p.who, flags=re.ASCII)


def name_records(box, names, log):
    """Give every new record its hash name, by Organum's own rule, in all the files that use it."""
    spec = importlib.util.spec_from_file_location("organum_check", box / "scripts" / "check.py")
    check = importlib.util.module_from_spec(spec)
    here = os.getcwd()
    os.chdir(box)
    try:
        spec.loader.exec_module(check)
        check.subprocess = SimpleNamespace(run=lambda *a, **k: subprocess.run(*a, **{**k, "encoding": "utf-8"}))   # Windows
        said = io.StringIO()
        try:
            with contextlib.redirect_stdout(said): es = check.entries()
        except SystemExit: raise Problem(said.getvalue().strip())
        texts = {f: open(f, encoding="utf-8").read() for f in names}
        given = []
        for e in es:                                      # a file's entries come after those of the files it imports
            f = check.path_of(e) if "name" in e else None
            if f not in texts or e["kind"] != "record": continue
            if check.short(e) == check.record_name(e): continue
            first = e["name"]
            for _ in range(2):      # the text may hold the old name inside other words, so hash it again once that name is gone
                new, old = check.record_name(e), check.short(e)
                for g, t in texts.items():
                    texts[g] = re.sub(rf"(?<![\w.'])((?:\w+\.)*){old}(?![\w'@])",
                                      lambda m: m[1] + new if not m[1] or e["name"].endswith("." + m[1] + old) else m[0], t)
                for g, t in texts.items(): write(g, t)
                e["name"] = e["name"].removesuffix(old) + new
            given.append(f"* `{first.rsplit('.', 1)[-1]}@...` in the log is `{e['name']}`")
        if given and log in texts: write(log, texts[log] + "\n/-! The names of the records here:\n\n" + "\n".join(given) + "\n-/\n")
    finally:
        os.chdir(here)
