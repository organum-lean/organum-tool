"""Plugins: programs named in organum.toml that read other kinds of file, follow a Lean definition in another
language, or add a command. Each runs on its own and only hands over text, so what holds, what agrees and what
may be published is still decided by Lean, by the tool's comparison and by Organum's rules."""

import json
import os
import shlex
import shutil
import subprocess
import sys
from types import SimpleNamespace

from .project import Problem, run


def words(line):
    """A command line as a list; `python` is the Python the tool runs on, so that it means the same everywhere."""
    if not isinstance(line, str) or not line.strip():
        raise Problem(
            f'organum.toml: a plugin is a command, such as "python tools/read_xlsx.py", got {line!r}'
        )
    first, *rest = shlex.split(line)
    return [
        sys.executable if first in ("python", "python3") else shutil.which(first) or first,
        *rest,
    ]


def lines(p):
    """Every plugin the project names."""
    return [
        *p.readers.values(),
        *p.commands.values(),
        *p.explain.values(),
        *(l.get("run") for l in p.links),
        *(r["made_by"] for r in p.records if r.get("made_by")),
    ]


def files(p):
    """The plugins' files that are in the project; a check depends on them too."""
    named = [(p.root / w).resolve() for line in lines(p) for w in words(line)]
    return [f for f in named if f.is_file() and f.is_relative_to(p.root)]


def output(p, line, *args, input=""):
    """What a plugin prints, given some arguments and some text."""
    out = run([*words(line), *args], p.root, input=input, env={**os.environ, "PYTHONUTF8": "1"})
    if out.returncode:
        raise Problem(
            f"`{line}` failed:\n"
            + "\n".join("  " + l for l in out.stderr.strip().splitlines()[-8:])
        )
    return out.stdout


def plain(v):
    """A value as JSON has it: a structure becomes an object, a pair a list."""
    if isinstance(v, SimpleNamespace):
        return {k: plain(x) for k, x in vars(v).items()}
    return [plain(x) for x in v] if isinstance(v, (list, tuple)) else v


def answers(p, line, inputs):
    """The answers of a program that reads one JSON list of arguments per line and prints one JSON answer per line."""
    said = output(
        p, line, input="".join(json.dumps(plain(x), ensure_ascii=False) + "\n" for x in inputs)
    ).splitlines()
    if len(said) != len(inputs):
        raise Problem(
            f"`{line}` was given {len(inputs)} lines and printed {len(said)}; it must print one answer for each"
        )
    try:
        return [json.loads(l) for l in said]
    except json.JSONDecodeError:
        raise Problem(
            f"`{line}` printed a line that is not JSON: {next(l for l in said if not is_json(l))[:100]!r}"
        )


def is_json(l):
    try:
        json.loads(l)
        return True
    except json.JSONDecodeError:
        return False


def command(p, name, args):
    """Run a command the project adds. ORGANUM_CHECK names a file with the result of the last check."""
    env = {**os.environ, "PYTHONUTF8": "1", "ORGANUM_CHECK": str(p.last_check)}
    try:
        return subprocess.run([*words(p.commands[name]), *args], cwd=p.root, env=env).returncode
    except FileNotFoundError as e:
        raise Problem(f"organum {name}: no program {e.filename}")
