"""Who you are in Organum: a number, drawn at random on your computer and kept there, and the name people read beside it.
The number goes into every record you enter. Your name and your accounts don't, so they can change, or be forgotten."""
import json, os, secrets, tomllib
from pathlib import Path

from .project import Problem, write


def settings(): return Path(os.environ.get("ORGANUM_ME") or Path.home() / ".organum" / "me.toml")


def read():
    """(number, name) on this computer, or None before there is one."""
    if not settings().is_file(): return None
    try: t = tomllib.loads(settings().read_text(encoding="utf-8")); return str(t["number"]), str(t["called"])
    except (tomllib.TOMLDecodeError, KeyError) as e: raise Problem(f"{settings()} can't be read ({e}). It holds your number and name, as: number = \"4827105936\", called = \"Ann\"")


def keep(number, called):
    write(settings(), "# Who you are in Organum. Keep the number: on another computer, `organum who NUMBER --called NAME` uses it there too.\n"
          f"number = {json.dumps(number)}\ncalled = {json.dumps(called, ensure_ascii=False)}\n")
    return number, called


def draw(called): return keep(str(secrets.randbelow(9 * 10**9) + 10**9), called)
