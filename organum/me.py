"""Who you are in Organum: a tag, which is the fingerprint of a key made on your computer (keys.py), and the name people read beside it.
The tag goes into every record you enter. Your name and your accounts don't, so they can change, or be forgotten."""

import json
import os
import sys
import tomllib
from pathlib import Path

from . import keys
from .project import Problem, write


def settings():
    return Path(os.environ.get("ORGANUM_ME") or Path.home() / ".organum" / "me.toml")


def read():
    """(tag, name) on this computer, or None before there is one."""
    if not settings().is_file():
        return None
    try:
        t = tomllib.loads(settings().read_text(encoding="utf-8"))
        if "tag" not in t and "number" in t:
            return draw(
                str(t["called"]), was=str(t["number"])
            )  # before Dec 29, 2026 it was a random number
        return str(t["tag"]), str(t["called"])
    except (tomllib.TOMLDecodeError, KeyError) as e:
        raise Problem(
            f'{settings()} can\'t be read ({e}). It holds your tag and name, as: tag = "32 letters and digits", called = "Ann"'
        )


def keep(tag, called, was=None):
    write(
        settings(),
        "# Who you are in Organum. The key behind the tag is in the folder keys beside this file.\n"
        f"tag = {json.dumps(tag)}\ncalled = {json.dumps(called, ensure_ascii=False)}\n"
        + (f"number = {json.dumps(was)}      # what you had before keys\n" if was else ""),
    )
    return tag, called


def draw(called, was=None):
    tag = keys.start()
    if was:
        print(
            f"Your number {was} is replaced by a key of your own. In each project of yours, put the new tag in organum.toml as `submitter`, then run `organum record`.",
            file=sys.stderr,
        )
    print(
        f"Your tag in Organum is {tag}. Every record you enter carries it, and what you publish is signed with the key behind it.\n"
        f"! Move your spare key somewhere else now, such as a USB stick: {keys.path(tag, spare=True)}\n"
        "  If this computer is lost or the key is stolen, only the spare can say so in your name. Nobody can make you another.",
        file=sys.stderr,
    )
    return keep(tag, called, was)
