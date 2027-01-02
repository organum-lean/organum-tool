"""Mathlib, for a project that turns it on with `mathlib = true` in organum.toml. Everybody uses one exact version, the one below, so
that work built on it fits together. It arrives compiled from Mathlib's own server; work of others that builds on it is rechecked
against these files, and they themselves only once, by Organum: FINGERPRINT is of the files that passed that recheck."""

import hashlib
import json
import os
import re
from pathlib import Path

from .project import Problem, run, write

URL, VERSION, REV = (
    "https://github.com/leanprover-community/mathlib4",
    "v4.37.0-rc2",
    "0c200c9b54fe785fbaeea52be8f47c60245788bc",
)
FINGERPRINT = "6a4285c5e931aa4251c8d3f91c79dbfdd4db5db56c7b5d698eafe924877a6aac"  # Dec 27, 2026: `leanchecker --fresh Mathlib`, 25 minutes
MODULE = re.compile(r"Mathlib(\.\w+)*")


def imports(texts):
    """The modules of Mathlib that these Lean files import themselves."""
    return sorted(
        {
            m
            for t in texts
            for m in re.findall(r"(?m)^\s*(?:public )?(?:meta )?import (?:all )?(\S+)", t)
            if MODULE.fullmatch(m)
        }
    )


def fingerprint(root):
    """One for all the compiled files of Mathlib and of what it is built on, by name and content. The same on every system."""
    packages, out = root / ".lake" / "packages", []
    try:
        needs = [
            x["name"]
            for x in json.loads(
                (packages / "mathlib" / "lake-manifest.json").read_text(encoding="utf-8")
            )["packages"]
        ]
    except FileNotFoundError:
        needs = []
    for name in ["mathlib", *needs]:
        lib = packages / name / ".lake" / "build" / "lib" / "lean"
        for f in lib.rglob("*"):
            if f.is_file() and f.suffix not in (".trace", ".hash", ".ilean"):
                with open(f, "rb") as h:
                    out.append(
                        (
                            f"{name}/{f.relative_to(lib).as_posix()}",
                            hashlib.file_digest(h, "sha256").hexdigest(),
                        )
                    )
    return hashlib.sha256("".join(f"{n} {h}\n" for n, h in sorted(out)).encode()).hexdigest()


def ready(root):
    """See that a project has this Mathlib, fetching it the first time."""
    lake, done, here = (
        root / "lakefile.toml",
        root / ".lake" / "organum-mathlib",
        root / ".lake" / "packages" / "mathlib",
    )
    if not lake.is_file():
        raise Problem(
            "this project has no lakefile.toml, so the tool can't add Mathlib. Projects of `organum new` have one"
        )
    text = lake.read_text(encoding="utf-8")
    entry = next(
        (x for x in re.split(r"(?m)^(?=\[)", text) if re.search(r'(?m)^name\s*=\s*"mathlib"', x)),
        None,
    )
    if entry and REV not in entry:
        raise Problem(
            f"lakefile.toml asks for another Mathlib than the one everybody uses with Organum. Take that [[require]] out, and the tool writes its own: {VERSION}"
        )
    if not entry:
        write(
            lake,
            re.sub(
                r"(?m)^(?=\[)",
                f'[[require]]\nname = "mathlib"\ngit = "{URL}"\nrev = "{REV}"      # {VERSION}, the one that Organum uses\n\n',
                text,
                count=1,
            ),
        )
    want = f"{REV} {FINGERPRINT}\n"
    if here.is_dir() and done.is_file() and done.read_text(encoding="utf-8") == want:
        return
    print(
        f"Getting Mathlib {VERSION}: about 0.5 GB to download and 8 GB on disk, once for this project. It takes a few minutes ...",
        flush=True,
    )
    for cmd in (["lake", "update", "mathlib"], ["lake", "exe", "cache", "get"]):
        out = run(cmd, root)
        if out.returncode:
            raise Problem(
                f"could not get Mathlib (`{' '.join(cmd)}`):\n"
                + (out.stdout + out.stderr).strip()[-600:]
            )
    if FINGERPRINT and fingerprint(root) != FINGERPRINT:
        raise Problem(
            "the compiled Mathlib that arrived is not the one Organum rechecked, so nothing was built on it. Delete .lake/packages/mathlib and the folder "
            f"{Path(os.environ.get('MATHLIB_CACHE_DIR') or Path.home() / '.cache' / 'mathlib')}, and try again. If it happens twice, please report it"
        )
    write(done, want)


def told():
    """What a reader has to know about it."""
    return f"Mathlib {VERSION}, " + (
        "the files that Organum rechecked with Lean's kernel"
        if FINGERPRINT
        else "compiled by its own project. Organum hasn't rechecked it with Lean's kernel yet"
    )
