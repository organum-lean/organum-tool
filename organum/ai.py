"""One way to ask any AI. The person sets it up once, for themselves, outside every project: a command on their computer that
reads a question and prints an answer, or an address that speaks the common chat format, with a key. No AI is built in.

A key is never written down here, only the name of the environment variable that holds it. A project can't choose
the AI, so that opening somebody else's project never sends your files anywhere."""

import base64
import http.client
import json
import mimetypes
import os
import re
import shutil
import subprocess
import tempfile
import tomllib
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from .plugins import words
from .project import Problem, write

LARGEST = 20_000_000  # bytes of one file sent with a question
WAIT = 900  # seconds for an answer
HOW = (
    "To connect one, give a command on your computer, or an address and a key:\n"
    '  organum set ai mine --command "PROGRAM" --model "which AI it is"\n'
    "  organum set ai mine --address https://.../chat/completions --model MODEL --key NAME_OF_THE_VARIABLE"
)


def settings():
    return Path(os.environ.get("ORGANUM_AI") or Path.home() / ".organum" / "ai.toml")


def known():
    """The person's connections, by name, and the one in use."""
    if not settings().is_file():
        return {}, None
    try:
        t = tomllib.loads(settings().read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        raise Problem(f"{settings()}: {e}")
    return {k: v for k, v in t.items() if isinstance(v, dict)}, t.get("use")


def keep(all_, use):
    q = lambda s: json.dumps(s, ensure_ascii=False)
    write(
        settings(),
        "# How organum asks an AI, for you alone. `key` is the name of an environment variable, never the key.\n"
        f"use = {q(use)}\n"
        + "".join(
            f"\n[{n}]\n" + "".join(f"{k} = {q(v)}\n" for k, v in c.items()) for n, c in all_.items()
        ),
    )


def local(host):
    return host in ("localhost", "127.0.0.1", "::1")


def sound(c):
    """Refuse a connection that can't work, or that would write a key down or send it in the open."""
    if bool(c.get("command")) == bool(c.get("address")):
        raise Problem("an AI is reached by a --command or an --address, one of the two")
    if not c.get("model"):
        raise Problem("say which AI it is, with --model. Records it reads will name it")
    if c.get("command"):
        if c.get("key"):
            raise Problem("--key goes with an --address. A command signs in by itself")
        words(c["command"])
        return
    u = urllib.parse.urlsplit(c["address"])
    if u.username or u.password or u.query:
        raise Problem(
            "the address can't hold a name, a password or anything after `?`. Put the key in an environment variable, and give its name with --key"
        )
    if u.scheme != "https" and not (u.scheme == "http" and local(u.hostname)):
        raise Problem(
            "the address must start with https://, unless it is on this computer (http://localhost)"
        )
    if c.get("key") and not re.fullmatch(r"[A-Z][A-Z0-9_]{0,60}", c["key"]):
        raise Problem(
            "--key is the NAME of an environment variable, in capitals, such as MY_AI_KEY. Never give the key itself"
        )  # don't repeat what was typed


def chosen(name=None):
    all_, use = known()
    if not all_:
        raise Problem("no AI is connected. " + HOW)
    name = name or use
    if name not in all_:
        raise Problem(f"no AI called {name}. There are: {', '.join(all_)}")
    sound(all_[name])
    return all_[name]


def where(c):
    return f"`{c['command']}`" if c.get("command") else urllib.parse.urlsplit(c["address"]).hostname


def ask(c, question, file=None):
    """The answer, and the name of the AI that gave it."""
    if file and file.stat().st_size > LARGEST:
        raise Problem(
            f"{file.name} is over {LARGEST // 1_000_000} MB. Give the pages that hold the data"
        )
    said, who = (by_command if c.get("command") else by_address)(c, question, file)
    if not said.strip():
        raise Problem(f"{who} gave no answer")
    return said, re.sub(r"\s+", " ", who).strip()


def by_command(c, question, file):
    """The question goes in on standard input. The command runs in an empty folder that holds only the file, so it can't see the project."""
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        if file:
            shutil.copy(file, Path(d) / file.name)
            question += f"\n\nThe file is {file.name}, in the current folder."
        try:
            out = subprocess.run(
                words(c["command"]),
                cwd=d,
                input=question,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=WAIT,
            )
        except FileNotFoundError as e:
            raise Problem(f"no program {e.filename}")
        except subprocess.TimeoutExpired:
            raise Problem(f"`{c['command']}` gave no answer in {WAIT // 60} minutes")
    if out.returncode:
        raise Problem(
            f"`{c['command']}` failed:\n"
            + "\n".join("  " + l for l in (out.stderr or out.stdout).strip().splitlines()[-8:])
        )
    return out.stdout, c["model"]


def parts(question, file):
    """A question with a file, in the common chat format: text as text, a picture as a picture, a PDF as a file."""
    if not file:
        return question
    data, kind = file.read_bytes(), mimetypes.guess_type(file.name)[0] or ""
    if kind.startswith("image/") or kind == "application/pdf":
        url = f"data:{kind};base64,{base64.b64encode(data).decode()}"
        return [
            {"type": "text", "text": question},
            {"type": "image_url", "image_url": {"url": url}}
            if kind != "application/pdf"
            else {"type": "file", "file": {"filename": file.name, "file_data": url}},
        ]
    try:
        text = data.decode("utf-8-sig")
    except UnicodeDecodeError:
        raise Problem(f"an AI reads text, pictures and PDF here, and {file.name} is none of them")
    return f"{question}\n\nThe file {file.name}:\n\n{text}"


class Stay(urllib.request.HTTPRedirectHandler):
    """Never follow a redirect: it would take the key to another address."""

    def redirect_request(self, *a, **k):
        return None


def by_address(c, question, file):
    key = os.environ.get(c["key"], "").strip() if c.get("key") else ""
    if c.get("key") and not key:
        raise Problem(
            f"{c['key']} is not set here. Put your key in that environment variable, then open a new terminal"
        )
    hide = lambda s: s.replace(key, "[key]") if key else s
    req = urllib.request.Request(
        c["address"],
        data=json.dumps(
            {"model": c["model"], "messages": [{"role": "user", "content": parts(question, file)}]}
        ).encode(),
        headers={
            "Content-Type": "application/json",
            "User-Agent": "organum",
            **({"Authorization": f"Bearer {key}"} if key else {}),
        },
    )
    host = where(c)
    try:
        with urllib.request.build_opener(Stay).open(req, timeout=WAIT) as r:
            j = json.loads(r.read())
        if j.get("error"):
            raise Problem(hide(f"{host}: {str(j['error'])[:500]}"))
        choice = j["choices"][0]
        said = choice["message"]["content"] or ""
    except urllib.error.HTTPError as e:
        raise Problem(
            hide(f"{host} answered {e.code}: {e.read(500).decode('utf-8', 'replace')}")
        ) from None
    except (OSError, http.client.HTTPException) as e:
        raise Problem(hide(f"could not reach {host}: {e}")) from None
    except (ValueError, KeyError, IndexError, TypeError, AttributeError):
        raise Problem(f"{host} did not answer in the common chat format") from None
    if choice.get("finish_reason") == "length":
        raise Problem(
            f"{host}: the answer was cut off before its end, so nothing was kept. Ask for fewer rows"
        )
    model = j.get("model")
    return said, model if isinstance(model, str) and model else c[
        "model"
    ]  # the one that answered, not the one we asked for
