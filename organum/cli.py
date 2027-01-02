"""organum: work on Organum entries on your own machine.

The usual way: start a project, open it with an AI, write what you want, certify the page it shows you, and get an answer.

  organum new NAME           start a project in a new folder, with a small example
  organum certify NAME       say that a challenge's Lean asks for what its words say; with --explain, your AI puts the Lean in plain words first
  organum check              check everything again: data, proofs, challenges, software and the paper's sentences
  organum show NAME          one statement: whether it holds, who certified what it answers, and the records it rests on. With --verdict, for programs.
                             Also: show claims, show page, show log, show me
  organum publish            publish the project in your own repository on GitHub, where Organum's check runs and GitHub signs that it passed

Your AI types these for you. You can too:
  organum find [WORDS]       what is known in your project, and then what others published; with --here, only your project
  organum record WHAT        enter data after you saw it: a file, an https address, --typed for rows you type, or a name that waits for you.
                             With --run "python dice.py", it runs a program and enters what that gives, with the details of the run.
                             With --ask "what to look for", your AI reads it from a paper or a picture.
                             Without WHAT: enter again every file that changed
  organum answer NAME FILE   check an answer to a challenge, and keep it if it is right; without FILE, your AI tries
  organum prove FILE         check any result in Lean, and keep it if it is proved from the project's records. Nobody has to certify anything for that

When you need them:
  organum ask "WISH"         your AI turns what you want into a challenge in Lean, and says what it decided for you
  organum use OWNER/PROJECT  build on what somebody published; without a name, see whether anything in use changed; with --stop, end it
  organum withdraw NAME      take a record of yours out; with --wrong "why", it stays and is marked as wrong. That also works for your certification
                             of a challenge, and for what somebody else made it is an objection, which readers see
  organum open OWNER/PROJECT make a copy of a published project, to try it and change it
  organum set                your name, your key, or the AI you connect: set name, set key, set ai
  organum freeze CLAIM       save a paper's claim as it is, just before its test runs

A project can add its own commands, file readers and languages: see "Plug-ins" in the guide,
https://github.com/organum-lean/organum-tool/blob/main/GUIDE.md

Everything stays on your machine until you type `organum publish`.
"""

import argparse
import contextlib
import datetime
import difflib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import (
    again,
    ai,
    answers,
    base,
    checkup,
    drafting,
    drawing,
    keys,
    me,
    plugins,
    prints,
    sentences,
    share,
    software,
    trust,
    verdicts,
    why,
)
from . import before as bef
from . import challenges as chal
from . import claims as cl
from . import entering as ent
from . import explain as exp
from . import page as pg
from . import records as rec
from . import show as showing
from . import signatures as sig
from .platform import Log, describe, files_hash, fingerprint, organum
from .project import OLD, Problem, Project, alone, build, find_lean, nearest, script, write
from .project import short as whose
from .template import example, template, without_example

STANDARD = chal.STANDARD


def ask(value, question, options=None):
    """What was given, or the person's answer if there is someone at a terminal to ask."""
    while not value and sys.stdin.isatty():
        said = input(question + (f" ({', '.join(options)})" if options else "") + ": ").strip()
        value = said if not options or said in options else None
    return value


def new(a):
    root = Path(a.name)
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", a.name):
        raise Problem("the name must be one capitalised word, such as Ponds")
    if root.exists():
        raise Problem(f"{a.name} exists already")
    try:
        root.mkdir()
        root.rmdir()  # before a key is made for somebody new
    except OSError as e:
        raise Problem(
            f"a project can't be made in this folder, {Path.cwd()}: {reason(e)}. Go to a folder of your own first, such as with `cd ~`, and try again"
        )
    who, called = person(a)
    for f, text in template(a.name, who, called).items():
        write(root / f, text)
    p = Project(root)
    rec.refresh(p)
    enter(p, Log(p))
    print(
        f"✓ Started {a.name}, with a small example in it. Next:\n  cd {a.name}\n"
        + (
            "  claude\nThen write what you want, in your own words."
            if in_claude_code()
            else "  organum check\nOr open it with an AI, which reads AGENTS.md first, and write what you want in your own words."
        )
    )


CONNECTOR = ["organum", "--marketplace", "organum-lean/claude-connector"]


def in_claude_code():
    """Whether Claude Code has the connector, for all projects of this person. If not, and somebody is at the terminal, offers to add it."""
    if not (claude := shutil.which("claude")):
        return False
    by_hand = f"To use it in Claude Code, type there once:\n  /plugin install {' '.join(CONNECTOR)}"
    if not sys.stdin.isatty():
        print(by_hand)
        return False
    does = lambda *args: subprocess.run(
        [claude, "plugin", *args],
        cwd=Path.home(),  # the connector of a single project is no use in this one
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )
    try:
        if "organum@organum" in does("list").stdout:
            return True
        if not person_says("You have Claude Code. Add Organum to it, for all your projects"):
            print(by_hand)
            return False
        if (out := does("install", *CONNECTOR)).returncode:
            print(f"! That didn't work: {(out.stderr or out.stdout).strip()[-300:]}\n{by_hand}")
            return False
    except (OSError, subprocess.TimeoutExpired) as e:
        print(f"! Claude Code didn't answer ({type(e).__name__}). {by_hand}")
        return False
    print("✓ Claude Code has Organum now")
    return True


def reason(e):
    """What the computer said about a file, without the number it has for that."""
    return (e.strerror or type(e).__name__).lower()


def no_utf8(folder):
    """A Lean file or a setting of the project that isn't saved as UTF-8, as far as one can be found."""
    for f in sorted(
        [*folder.glob("*.toml"), *folder.glob("[!.]*.lean"), *folder.glob("[!.]*/**/*.lean")]
    ):
        try:
            f.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            return f.relative_to(folder).as_posix()
        except OSError:
            pass
    return "a file it needs"


def person(a):
    """Whose project it will be: (tag, name). Makes a key the first time."""
    if a.submitter:
        who, called = a.submitter, a.called or a.submitter
    elif mine := me.read():
        who, called = mine[0], a.called or mine[1]
    else:
        called = ask(a.called, "The name people see beside your work")
        if not called:
            raise Problem('say which name people see beside your work: --called "Your name"')
        who, called = me.draw(called)
    if not trust.TAG.fullmatch(who):
        raise Problem(
            f"{who!r} is not a tag in Organum. Leave out --submitter to use yours, or to get one"
        )
    return who, called


def open_(a):
    """A copy of somebody's published project, as it was when it passed Organum's check."""
    if not a.project:
        raise Problem(
            "the window isn't there yet. `organum show page` writes your project as a page to read, and `organum open OWNER/PROJECT` copies a published one"
        )

    def yes(question):
        at_terminal("opens somebody else's project, since their code can run on this computer")
        return person_says(question)

    root = share.opened_copy(a.project, lambda: person(a), yes)
    print(
        f"✓ {root.name} is a copy of your own. What was in it keeps the names of who made it. Next:\n  cd {root.name}\n  organum check\n"
        f"It is for trying things. To publish work of your own that builds on it, start a project with `organum new` and take it in: organum use {a.project}"
    )


def set_(a):
    """Your name, your key, or an AI of yours."""
    if a.what == "ai":
        return connect(a)
    if (a.replace or a.since) and a.what != "key":
        raise Problem("--replace and --since are for a key: organum set key FILE --replace")
    if a.command_ or a.address or a.model or a.key or a.try_ or a.remove:
        raise Problem("these options are for an AI: organum set ai NAME ...")
    if not a.value:
        raise Problem(
            f"say which: organum set {a.what} "
            + (
                '"Your name"'
                if a.what == "name"
                else "FILE, a key file from another computer or your spare key"
            )
        )
    mine = me.read()
    if a.what == "name":
        me.keep(mine[0], a.value) if mine else me.draw(a.value)
    else:
        if a.since and not a.replace:
            raise Problem(
                "--since goes with --replace: the day from which the old key no longer counts"
            )
        if a.replace:
            since = a.since and a.since + (
                "T00:00:00Z" if re.fullmatch(r"\d{4}-\d\d-\d\d", a.since) else ""
            )
            tag = keys.change(a.value, since)
            print(
                f"✓ a new key counts from {keys.own(tag)['keys'][-1]['since']}. Your tag stays the same. Others hear of it when you publish again, so do that soon.\n! Move the new spare key somewhere else: {keys.path(tag, spare=True)}"
            )
        else:
            k = keys.read(a.value)
            tag = k["tag"]
            if k["public"] != k["keys"][-1]["key"]:
                raise Problem(
                    "this is a spare key. It is only for announcing a new key: organum set key FILE --replace"
                )
            if (here := keys.own(tag)) and len(here["keys"]) > len(k["keys"]):
                raise Problem("this computer has a newer key for the same tag")
            keys.keep(tag, k["keys"], k["private"])
        me.keep(tag, mine[1] if mine else tag)
    identity()


def identity():
    mine = me.read()
    if not mine:
        raise Problem(
            'you have no key yet. `organum set name "Your name"` makes one, and so does your first `organum new`'
        )
    print(
        f"You are {mine[1]}, tag {mine[0]}. New projects here use both. A project that exists keeps what its organum.toml says.\n"
        + (
            f"Your key: {keys.path(mine[0])}. To use it on another computer, bring that file there yourself, then: organum set key FILE\n"
            if keys.path(mine[0]).is_file()
            else "! The key behind this tag is not on this computer, so you can't publish with it here\n"
        )
        + (
            f"! Your spare key is still on this computer. Move it somewhere else: {keys.path(mine[0], spare=True)}"
            if keys.path(mine[0], spare=True).is_file()
            else "Your spare key is somewhere else, as it should be"
        )
    )


A_RUN = " (a program's run)"
NOBODY = "organum.toml: say who you are, with `submitter`. `organum show me` says your tag"


def record(a):
    if sys.stdin.isatty() or a.run_:
        return recorded(a)  # nobody waits for a person, or for a program that runs for hours
    with alone(Project().root):
        return recorded(a)


def recorded(a):
    p = Project()
    if a.compared:
        return compare(p, a)
    if a.again:
        r = next((r for r in p.records if r.get("name") == a.file), None)
        if not r or not r.get("run"):
            raise Problem(
                "say which record of a program's run to repeat: organum record NAME --again. There are: "
                + (", ".join(r["name"] for r in p.records if r.get("run")) or "none")
            )
        same, words = rec.run_again(p, r)
        print(words)
        return 0 if same else 1
    if not p.submitter:
        raise Problem(NOBODY)
    if a.source or a.rows or a.as_source:
        raise Problem(
            "--source, --rows and --as-source go with --compared: which record, compared with what, and which rows"
        )
    a.read_by = (
        None if a.ask else a.ai
    )  # with --ask, --ai says which of the person's AIs reads it; without, which one already did
    if a.file in ent.waiting(p) or any(r.get("name") == a.file for r in p.records):
        return again_named(p, a)
    if not a.file and not a.typed and not a.run_:
        for r in p.records:  # a copied project: its records would pass as this person's
            f = rec.lean_file(p, r)
            if (
                f.is_file()
                and (m := re.search(r'submitter := "([^"]*)"', f.read_text(encoding="utf-8")))
                and m[1] not in (p.submitter, r.get("submitter"))
            ):
                print(
                    f"! {r['name']} was entered by {m[1]}, and will now say that {p.submitter} entered it. If that isn't you too, don't: take their project in with `organum use`, and the record stays theirs"
                )
        done = rec.refresh(p, seen_again(p, a.unseen))
        enter(p, Log(p))
        print("\n".join(f"wrote {f}" for f in done) or "nothing changed")
        if left := ent.waiting(p):
            print(f"Waiting for somebody to look: {', '.join(left)} (organum record NAME)")
        return 0
    return settle(p, ent.begin(p, a, ask), a.unseen)


HOW_TO_LOOK = (
    "Nothing is entered until a person has looked at it. In a terminal of your own: organum record {0}\n"
    "In Claude Code: /organum:record {0}\n"
    "If nobody will look, add --unseen, and the record will say so"
)


def seen_again(p, unseen):
    """What to do with a record that changed since somebody looked at it."""

    def look(r):
        if unseen:
            ent.seen(p, r)
        elif not sys.stdin.isatty():
            raise Problem(
                f"{ent.preview(p, r)}\n\n{r['name']} changed since {r['looked_by']} looked at it. {HOW_TO_LOOK.format(r['name'])}"
            )
        elif ent.look(p, r):
            ent.seen(p, r, p.who)
        else:
            raise Problem(
                f"{r['name']} was left as it was. Correct {r['file']}, then run `organum record` again"
            )

    return look


def again_named(p, a):
    """Something that has a name here already: a draft that waits for somebody to look, or a record whose file changed."""
    if (
        a.about
        or a.run_
        or a.ran
        or a.made_from
        or a.origin
        or a.detail
        or a.ask
        or a.ai
        or a.originals
        or a.made_by
        or a.type
        or a.shape
        or a.name
        or a.id
        and a.file not in ent.waiting(p)
    ):
        raise Problem(
            f"{a.file} is in this project already, so these options have no use. To enter it as it is now: organum record {a.file}. To start over: organum withdraw {a.file}"
        )
    if a.file in ent.waiting(p):
        return settle(
            p, ent.draft(p, a.file) | ({"id": a.id} if a.id else {}), a.unseen, a.despite
        )  # as it is now
    if a.despite:
        r = checkup.do(p, next(r for r in p.records if r["name"] == a.file))
        if r.get("found"):
            r["despite"] = a.despite
            rec.note_look(p, r)
            p = Project(p.root)
    done = rec.refresh(p, seen_again(p, a.unseen), only=a.file)
    enter(p, Log(p))
    print(
        "\n".join(f"wrote {f}" for f in done)
        or f"{a.file} is a record already, and its file didn't change"
    )


def settle(p, r, unseen, despite=None):
    """Show a draft to the person, and make it a record if they say so."""
    checkup.do(p, r)
    if despite and r.get("found"):
        r["despite"] = despite
    ent.save(p, r)
    if unseen:
        print(ent.preview(p, r) + "\n")
        if checkup.trouble(r):
            return 1
        entered(p, ent.seen(p, r))
        return 0
    if not sys.stdin.isatty():
        raise Problem(ent.preview(p, r) + "\n\n" + HOW_TO_LOOK.format(r["name"]))
    if ent.look(p, r):
        entered(p, ent.seen(p, r, p.who))
        return 0
    ent.save(p, r)
    print(
        f"Nothing is entered. The table is {r['file']}: correct it, then `organum record {r['name']}`. Or drop it: `organum withdraw {r['name']}`"
    )
    return 1


def entered(p, r):
    """Make a draft a record. Lean refuses it if something that must be known is not."""
    rec.buildable(p, r, rec.lean_text(p, r, "2000-01-01"))
    toml = p.root / "organum.toml"
    write(toml, toml.read_text(encoding="utf-8").rstrip() + "\n\n" + rec.entry(r))
    ent.drop(p, r["name"])
    p = Project(p.root)
    rec.refresh(p, only=r["name"])
    enter(p, Log(p))
    print(
        f"✓ {r['name']} is a record. Use it with `import {p.lean[0]}.Data.{rec.capital(r['name'])}`, as `{r['name']}.value`"
    )


def reentered(p, r):
    """Write a record again that changed, after somebody looked at what it is now."""
    rec.note_look(p, r)
    p = Project(p.root)
    rec.refresh(p, only=r["name"])
    enter(p, Log(p))


def connect(a):
    """The person's own AIs: connect one, choose one, try one, or let one go."""
    all_, use = ai.known()
    given = {
        k.rstrip("_"): v for k in ("command_", "address", "model", "key") if (v := getattr(a, k))
    }
    if not a.value:
        raise Problem(
            "say which: organum set ai NAME. "
            + (f"There are: {', '.join(all_)}" if all_ else ai.HOW)
        )
    if given:
        if not re.fullmatch(r"[A-Za-z][\w-]*", a.value, re.ASCII) or a.value == "use":
            raise Problem("give it a name of one word: organum set ai mine ...")
        ai.sound(given)
        all_ |= {a.value: given}
        ai.keep(all_, a.value)
        print(
            f"✓ {a.value} is connected, and is the one in use. It's kept in {ai.settings()}, for you alone. To try it: organum set ai {a.value} --try"
        )
    if a.value not in all_:
        raise Problem(
            f"no AI called {a.value}. " + (f"There are: {', '.join(all_)}" if all_ else ai.HOW)
        )
    if a.remove:
        del all_[a.value]
        ai.keep(all_, use := use if use in all_ else next(iter(all_), ""))
        print(f"in use: {use or 'none'}")
    elif a.try_:
        c = ai.chosen(a.value)
        print(f"Asking {ai.where(c)} for one word ...", flush=True)
        said, who = ai.ask(c, "This is a test of the connection. Answer with the one word: ready")
        print(f"✓ {who} answered: {ent.plain(said.strip(), 200)}")
    elif not given:
        ai.keep(all_, a.value)
        print(f"in use: {a.value}")


def connected():
    """The person's own AIs, in words."""
    all_, use = ai.known()
    for n, c in all_.items():
        print(
            f"{'*' if n == use else ' '} {n}: {c.get('model')}, through {ai.where(c)}"
            + (f", key in {c['key']}" if c.get("key") else "")
        )
    if not all_:
        print(
            "No AI is connected, and none is needed: it writes challenges (`ask`), tries answers, reads papers (`record --ask`) and explains Lean (`certify --explain`).\n"
            + ai.HOW
        )


def ids(p):
    """The current id and origin of each record entered from a data file, by name."""
    return {
        r["name"]: (
            r["name"] + "@" + fingerprint(rec.lean_file(p, r).read_text(encoding="utf-8")),
            rec.origin(p, r),
        )
        for r in p.records
        if rec.lean_file(p, r).is_file()
    }


def enter(p, log, more=()):
    known = set(log.entered())
    for i, origin in [*ids(p).values(), *more]:
        if i not in known:
            log.do({"record": {"id": i, "origin": origin}})
            known.add(i)


def record_ids(p, index):
    """The id of every record of the project, by its Lean name, and the origin of those written in Lean: a record's id
    comes from its data file, or from its text if it was written in Lean."""
    here, by_name, more, mods = ids(p), {}, [], p.modules()
    for e in index:
        if e["kind"] != "record":
            continue
        short = e["name"].rsplit(".", 1)[-1]
        if e["name"] == f"Organum.{p.name}.{short}" and short in here:
            by_name[e["name"]] = here[short][0]
            continue
        lines = (
            mods[e["module"]]
            .read_text(encoding="utf-8")
            .splitlines()[e["lines"][0] - 1 : e["lines"][1]]
        )
        by_name[e["name"]] = short + "@" + fingerprint("\n".join(lines))
        more.append(
            (
                by_name[e["name"]],
                route
                if (route := e["intake"]["route"]) != "<not a literal>"
                else "written in Lean",
            )
        )
    return by_name, more


def taken_back(p, file):
    """Sign that an earlier signature of one's own no longer counts."""
    try:
        s = sig.read(json.loads((p.root / file).read_text(encoding="utf-8")))
    except (OSError, ValueError):
        s = None
    if not s:
        raise Problem(f"{file} is not a signed statement")
    if s["says"] in sig.STAY:
        raise Problem(
            'a certification can\'t be taken back. Say that it was wrong: organum withdraw NAME --wrong "why"'
            if s["says"] == "certified"
            else "a mark that something is wrong can't be taken back. If you were wrong, say so where people will read it"
        )
    key = keys.own(p.submitter)
    if not key or s["tag"] != p.submitter:
        raise Problem("only whoever signed it can take it back, with their key")
    return sig.keep(p, sig.sign(key, p.who, [s["id"]], "back")).relative_to(p.root).as_posix()


def withdraw(a):
    """Take back something of one's own: out of the project, or marked as wrong where readers see it."""
    p = Project()
    if a.example:
        print(
            "took the example out: "
            + ", ".join(without_example(p))
            + ". What you added yourself is as it was"
        )
        return
    if not a.name:
        raise Problem(
            "say which record: organum withdraw NAME. For the example: organum withdraw --example"
        )
    if share.KEY.fullmatch(a.name):
        raise Problem(
            f"{a.name} is somebody else's work. To stop using it: organum use --stop {a.name}"
        )
    if a.name.startswith("signatures/"):
        print(
            f"✓ taken back, in {taken_back(p, a.name)}. Keep both files: readers who got the first one see that it no longer counts, once this one is published or sent to them"
        )
        return
    if a.replaced_by and a.wrong is None:
        raise Problem('--replaced-by goes with --wrong "why"')
    if a.wrong is not None:
        if not a.wrong.strip():
            raise Problem('say why, for whoever reads it: --wrong "the sensor was broken"')
        if any(r.get("name") == a.name for r in p.records) or any(
            i.split("@")[0] == a.name for i in Log(p).entered()
        ):
            return retract(p, a)
        return object_(p, a)
    if a.name in ent.waiting(p) and not any(r.get("name") == a.name for r in p.records):
        r = ent.draft(p, a.name)
        ent.drop(p, a.name)
        print(
            f"dropped the draft {a.name}; {', '.join([r['file'], *r.get('originals', [])])} is still there"
        )
        return
    try:
        left = rec.remove(p, a.name)
    except Problem as e:
        raise Problem(
            f'{e}\nIf it is wrong, it can stay and be marked: organum withdraw {a.name} --wrong "why"'
            if "still used" in str(e)
            else str(e)
        )
    print(f"took {a.name} out of the project; {left} is still there")


def object_(p, a):
    """Say that something other than one's own record is wrong. Whoever gave a certification ends it with that. What is said of anything else is signed, readers see
    it, and it ends nothing: an objection to somebody else's record or certification, or a notice about a definition or a statement, whoever wrote that."""
    if a.replaced_by:
        raise Problem("--replaced-by is for a record of your own")
    like = lambda n: (
        n.removeprefix("Organum.") == a.name.removeprefix("Organum.") or n.endswith("." + a.name)
    )
    certs, others, used = (
        {n: cs for n, cs in chal.certifications(p).items() if like(n)},
        share.asked(p),
        share.used(p),
    )
    theirs = {
        n: k
        for k in used.values()
        for n in [
            *k.bundle["records"],
            *k.bundle["challenges"],
            *(d["name"] for d in k.listing if d["kind"] != "record"),
        ]
        if like(n)
    }
    said, lines = {}, {}
    if not certs and not theirs:
        build(p.root)
        lines = {
            e["name"]: e["kind"] == "claim"
            for e in p.index(organum() / "scripts" / "Entries.lean")
            if e["kind"] != "record" and like(e["name"])
        }
    there = {*certs, *theirs, *lines}
    if len(there) != 1:
        raise Problem(
            f"there is more than one {a.name}. Give the whole name: {', '.join(sorted(n.removeprefix('Organum.') for n in there))}"
            if there
            else f"no {a.name} here: no record, no certified challenge, no definition and no claim"
        )
    full, reason, day, says = next(iter(there)), " ".join(a.wrong.split()), keys.now(), "wrong"
    if full in theirs and full in theirs[full].bundle["records"]:
        about, called = (
            theirs[full].bundle["records"][full]["fingerprint"],
            f"{full.rsplit('.', 1)[-1]}, a record by {theirs[full].called(80)}",
        )
    elif full in certs or full in others:
        cs = (
            [
                (c, None)
                for c in chal.given(
                    others[full]["all"], chal.objected(p), full, others[full]["fingerprint"]
                )
            ]
            if full in others
            else certs[full]
        )
        mine = [
            (c, f)
            for c, f in cs
            if c.get("who") == p.submitter
            and not (c.get("wrong") and not c.get("signed"))
            and c["ai"] == bool(a.ai)
            and (not a.ai or c["by"] == a.ai)
        ]
        if a.ai and not mine and full in certs:
            raise Problem(f"{chal.brief(full)} has no such certification that still stands")
        c, f = (mine or [(c, f) for c, f in cs if not c.get("wrong")] or [(None, None)])[0]
        if not c:
            raise Problem(f"{chal.brief(full)} has no such certification that still stands")
        about, called = (
            chal.name_of(c),
            f"the certification of {chal.brief(full)}, {chal.certifier(c)}",
        )
        if mine and f and not c.get("signed"):
            write(
                f,
                json.dumps(
                    {
                        **c,
                        "wrong": {
                            "reason": reason,
                            "who": p.submitter,
                            "by": p.who,
                            "ai": a.ai or "",
                            "when": day,
                        },
                    },
                    indent=1,
                    ensure_ascii=False,
                )
                + "\n",
            )
            print(
                f"marked as wrong: {called}\n  Answers to it stay proved, and are no longer accepted because of it. This can't be taken back. To certify it anew: organum certify {chal.brief(full)}\n"
                f"  kept in {f.relative_to(p.root).as_posix()}. Commit it, and whoever reads the project sees it"
            )
            return
        if mine:
            said = {
                "what": "You certified it, so this ends that.",
                "ask": "Do you say that it was wrong",
            }
    else:
        theorem = lines.get(
            full,
            any(d["name"] == full and d["kind"] == "claim" for d in theirs[full].listing)
            if full in theirs
            else False,
        )
        about, called, says = (
            chal.noted(p, {full: theorem})[full],
            f"the {'statement' if theorem else 'definition'} {chal.brief(full)}",
            "fails",
        )
        said = {
            "what": "This is a notice: it ends nothing, and readers see it with every result whose statement "
            + ("is this one." if theorem else "uses that definition."),
            "ask": "Do you say that it does not hold, or is faulty",
        }
    at_terminal("signs an objection")
    if not (key := keys.own(p.submitter)):
        raise Problem(share.NO_KEY.format(p.submitter))
    print(
        f"This is about {called}. {said.get('what', 'You did not make it, so what you say is an objection: readers see it, and it ends nothing.')} It is signed with your key, is public once it is published, and can't be taken back."
        + (
            f" Readers see that {a.ai}, an AI, says it, and that you let it use your key."
            if a.ai
            else ""
        )
    )
    if not person_says(f"{said.get('ask', 'Do you say that it is wrong')}, because: {reason}"):
        raise Problem("not signed")
    f = sig.keep(p, sig.sign(key, p.who, [about], says, why=reason, ai=a.ai or ""))
    print(
        f"✓ signed, in {f.relative_to(p.root).as_posix()}. It is published with this project. Or send that file to whoever made it, who can put it in their own folder `signatures` and publish again"
    )


def retract(p, a):
    log = Log(p)
    found = [i for i in log.entered() if i == a.name or i.split("@")[0] == a.name]
    if not found:
        raise Problem(f"no record {a.name}")
    if (now := ids(p).get(a.name, ("",))[0]) in found:
        found.append(now)  # a file put back as it was has an older id
    if a.replaced_by and (a.replaced_by == a.name or a.replaced_by not in ids(p)):
        raise Problem(
            f"{a.replaced_by} is not another record of this project. Enter the right data first: organum record FILE --name NAME"
        )
    answer = log.do({"retract": {"id": found[-1], "reason": a.wrong}})
    f = rec.note(
        p,
        "retractions",
        found[-1],
        {
            "record": found[-1],
            "reason": a.wrong,
            "who": p.submitter,
            "by": p.who,
            "when": log.steps[-1]["time"],
            **({"replacement": a.replaced_by} if a.replaced_by else {}),
            "claims": [c for c, i in answer["flagged"] if i == found[-1]],
        },
    )
    print(f"marked as wrong: {found[-1]}")
    for claim, i in answer["flagged"]:
        if i == found[-1]:
            print(f"  {claim} rests on it")
    print(
        f"  kept in {f.relative_to(p.root).as_posix()}. Commit it, and whoever reads the project sees it"
    )


def compare(p, a):
    """Keep that somebody compared a record with its source. For somebody else's record that is signed at once; for one's own, when it is published."""
    if not a.file:
        raise Problem("say which record: organum record NAME --compared")
    a.name = a.file
    if a.ai is not None and not a.ai.strip():
        raise Problem("name the AI: --ai NAME")
    if bad := rec.stale(p):
        raise Problem("\n".join(bad) + "\nrun `organum record`")
    known = {k: v[0] for k, v in ids(p).items()}
    if a.name not in known:
        known = {
            n.rsplit(".", 1)[-1]: i for n, i in ((again.last(p) or {}).get("records", {})).items()
        } | known  # written in Lean
    theirs = (
        {}
        if a.name in known
        else {
            n: k
            for k in share.used(p).values()
            for n in k.bundle["records"]
            if n == a.name or n.endswith("." + a.name)
        }
    )
    if len(theirs) > 1:
        raise Problem(
            f"there is more than one {a.name}. Give the whole name: {', '.join(n.removeprefix('Organum.') for n in theirs)}"
        )
    if a.name not in known and not theirs:
        raise Problem(f"no record {a.name}. There are: {', '.join(known) or 'none'}")
    if not a.ai and not sys.stdin.isatty():
        raise Problem(
            "run this in a terminal and answer yourself. An AI must say that it is one, with --ai NAME, and readers will see it"
        )
    if a.ai and (theirs or a.as_source):
        raise Problem("this is signed with a person's key, so only a person can say it")
    if (theirs or a.as_source) and not (key := keys.own(p.submitter)):
        raise Problem(share.NO_KEY.format(p.submitter))
    source = ask(a.source, "What did you compare it with")
    rows = ask(a.rows, "Which rows (all, or for example: 20 of 719, picked at random)")
    if not source or not rows:
        raise Problem(
            'say what it was compared with, and which rows: --source "table 2 of the paper" --rows all'
        )
    if not a.ai:
        if a.as_source:
            print(
                "You also say that you are its source: you, or those you speak for, published this data."
            )
        if theirs:
            print(
                f"It is a record of {next(iter(theirs.values())).by()}. What you say is signed with your key, and is public once it is published."
            )
        said = input(f'Does {a.name} say what the source says, in those rows? Type "yes": ')
        if said.strip().lower() != "yes":
            raise Problem(
                "not kept. Correct the data file, run `organum record`, and compare again"
            )
    if theirs:
        ((n, k),) = theirs.items()
        f = sig.keep(
            p,
            sig.sign(
                key,
                p.who,
                [k.bundle["records"][n]["fingerprint"]],
                "source" if a.as_source else "compared",
                source,
                rows,
            ),
        )
        print(
            f"✓ signed, in {f.relative_to(p.root).as_posix()}. It is published with this project. Or send that file to {k.called(80)}, who can put it in their own folder `signatures` and publish again"
        )
        return
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    f = rec.note(
        p,
        "compared",
        known[a.name],
        {
            **({"as_source": True} if a.as_source else {}),
            "record": known[a.name],
            "source": source,
            "rows": rows,
            "who": p.submitter,
            "by": a.ai or p.who,
            "ai": bool(a.ai),
            "when": now,
        },
    )
    print(
        f"✓ {a.name}: {rec.compared_by(json.loads(f.read_text(encoding='utf-8')))}\n  kept in {f.relative_to(p.root).as_posix()}; commit it with the record"
    )


def check(a):
    with alone(Project().root):
        return checked(a)


def checked(a):
    p = Project()
    p.last_check.unlink(missing_ok=True)
    _, heard = share.look(p)
    log, hashed, after = Log(p), files_hash(p), {}
    (p.root / ".organum" / "again.json").unlink(missing_ok=True)

    def failed():
        log.do({"check": {"files": hashed, "passed": False, "records": [], "claims": []}})

    try:
        bad = rec.stale(p)
        if bad:
            raise Problem("\n".join(bad) + "\nrun `organum record`")
        if p.records:
            print(
                f"✓ data      {again.count(len(p.records), 'record matches its file', 'records match their files')}"
            )
        theirs = share.used(p)
        for k in theirs.values():
            print(f"✓ used      {k.project} by {k.by()}, signed and unchanged{k.helped()}")
        entries = organum() / "scripts" / "Entries.lean"
        if p.mathlib:
            base.ready(p.root)
        build(
            p.root,
            why.explain,
            lambda out: again.report(p, out, entries, lambda index: record_ids(p, index)[0], after),
        )
        index = p.index(entries)
        extra = [
            f"{e['name']} uses {', '.join(sorted(set(e['axioms']) - STANDARD))}"
            for e in index
            if set(e["axioms"]) - STANDARD
        ]
        if extra:
            raise Problem("not proved from Lean's three axioms alone:\n" + "\n".join(extra))
        claims = [e for e in index if e["kind"] == "claim"]
        if bad := chal.rechecked(p, [c["name"] for c in claims]):
            raise Problem(bad)
        print(f"✓ proofs    {again.count(len(claims), 'claim holds', 'claims hold')}")
        if p.mathlib:
            print(f"{'✓' if base.FINGERPRINT else '!'} mathlib   {base.told()}")
        others = share.asked(p)
        told, stated = cl.read(p, index, {**chal.saved(p), **others})
        by_name, more = record_ids(p, index)
        before = again.last(p)
        if before and (line := again.held(before, by_name, claims)):
            print(line)
        asked = chal.state(p, told, by_name, index, wrong=marked(p, by_name)) + chal.theirs(
            p, told, others, trust.runs(p, index), marked(p, by_name)
        )
        if late := [s["name"].removeprefix("Organum.") for s in asked if s.get("old_form")]:
            raise Problem(
                "certified with an older version of the tool, whose fingerprints other programs can't make. Certify again:\n"
                + "\n".join(f"  organum certify {n}" for n in late)
            )
        late = [
            f"{s['name']} changed since it was {s['certified']}. Change it back, or read it again: organum certify {s['name'].removeprefix('Organum.')}"
            for s in asked
            if not s["same"]
        ]
        if late:
            raise Problem("\n".join(late))
        late = [
            f"{s['name']} changed since version {s['versions'][-1]['version']} was frozen. Change it back, or save it as a new version: "
            f'organum freeze {s["name"]} --results seen|unseen --note "why it changed"'
            for s in stated
            if s["changed"]
        ]
        if late:
            raise Problem("\n".join(late))
        said, wrong = sentences.compare(p, told)
        if wrong:
            raise Problem("the paper and its claims differ:\n" + "\n".join("  " + w for w in wrong))
        if p.paper:
            print(f"✓ paper     {len(said)} sentences say what their claims say")
    except Problem:
        if after:
            write(p.root / ".organum" / "again.json", json.dumps({"files": hashed, **after}) + "\n")
        failed()
        raise
    enter(p, log, more)
    again.keep(p, by_name, claims)
    told_of = rec.notes(p, "retractions")  # what others who hold the project said is wrong
    for i, note in told_of.items():
        if i in log.entered() and i not in log.ask()["retracted"]:
            log.do({"retract": {"id": i, "reason": note["reason"]}})
    seen = {
        n: rec.compared_by(c) for n, i in by_name.items() if (c := rec.notes(p, "compared").get(i))
    }
    lost, gone = share.standing(p, {r for c in claims for r in c["records"]})
    results, loose = [], []
    if p.software or p.links:
        try:
            loose = software.load(p)
            results = software.compare(p, index)
        except Problem:
            failed()
            raise
        for r in results:
            print(
                f"✓ software  {r['text']} agree on {r['tried']}"
                if r["ok"]
                else f"✗ software  {r['text']}: {r['why']}"
            )
        if loose:
            print(f"  not linked to a Lean definition: {', '.join(loose)}")
    ok = all(r["ok"] for r in results)
    answer = log.do(
        {
            "check": {
                "files": hashed,
                "passed": ok,
                "records": sorted(set(by_name.values())),
                "claims": [
                    [c["name"], [by_name[r] for r in c["records"] if r in by_name]] for c in claims
                ],
            }
        }
    )
    if left := ent.waiting(p):
        print(f"  not entered yet: {', '.join(left)} (organum record NAME)")
    runs = trust.runs(p, index)
    if claims and (a.claims or len(claims) <= 12):
        print("\nClaims, and the records each rests on:")
        for c in claims:
            print(
                f"  {c['name'].removeprefix('Organum.')}: {', '.join(whose(r) + A_RUN * (r in runs) for r in c['records']) or 'no record'}"
            )
        if any(r in runs for c in claims for r in c["records"]):
            print(
                "  What rests on a program's run is true of what that program gave. Lean didn't check what the program did"
            )
    loose_figures = cl.typed(told, claims, stated)
    if held := sorted(
        {
            n
            for c in claims
            if c["name"] not in loose_figures
            for n in told.get(c["name"], {}).get("holding", [])
            if not n.startswith((f"Organum.{p.name}.Answers.", f"Organum.{p.name}.Proved."))
        }
    ):
        print(
            f"\n! Figures or text are typed into {again.names([n.removeprefix(f'Organum.{p.name}.') for n in held], 6)}, and no record says where they come from.\n"
            "  A limit that you chose is fine there. What was measured or read somewhere belongs in a record."
        )
    if loose_figures:
        print(
            f"\n! {again.count(len(loose_figures), 'claim has', 'claims have')} figures or text but no record: {again.names(loose_figures, 6)}. That's fine for mathematics and made-up examples.\n"
            "  Figures you measured or read somewhere belong in a record, so that readers see where they came from."
        )
    if seen:
        print(
            "\nRecords compared with their source:\n"
            + "\n".join(f"  {n.rsplit('.', 1)[-1]}: {c}" for n, c in seen.items())
        )
        if rest := [n.rsplit(".", 1)[-1] for n in by_name if n not in seen]:
            print(f"  not yet: {again.names(rest)}")
    if free := [
        n.rsplit(".", 1)[-1]
        for n in by_name
        if not any(r.get("checkup") and n == f"Organum.{p.name}.{r['name']}" for r in p.records)
    ]:
        print(
            f"\n! The tool didn't check the data of {again.names(free)} when it was entered, since that was written in Lean or with an older version of the tool."
        )
    for r in p.records:
        if old := rec.outdated(p, r, by_name):
            print(
                f"\n! {r['name']} was made from {again.names(old)} as it was before a correction. If that changes it, make it again and correct {r['file']}"
            )
    if told_of:
        print("\nRetracted:\n" + "\n".join(f"  {rec.retracted_as(t)}" for t in told_of.values()))
    for s in asked:
        s["fallen"] = {
            c["name"]: f"it rests on {again.names([whose(r) for r in bad])}, which "
            + (
                "was marked as wrong"
                if any(by_name.get(r) in told_of for r in bad)
                else "no longer stands"
            )
            for c in claims
            if c["name"] in s["answers"]
            and (bad := [r for r in c["records"] if by_name.get(r) in told_of or r in lost])
        }
    if asked:
        print("\nChallenges:\n" + "\n".join(chal.lines(asked)))
    if new := chal.uncertified(
        p, index, {s["name"] for s in asked} | {s.get("lean") for s in stated}
    ):
        print(
            f"\nNot certified: {again.names([n.removeprefix(f'Organum.{p.name}.') for n in new], 6)}. If somebody should answer it, read it and certify it: organum certify NAME"
        )
    if (
        fails := [s for s in chal.objected(p) if s["says"] == "fails"]
    ) and claims:  # what people say of definitions and conditions that something here uses
        for n, l in chal.notices(
            p,
            p.lean_json(script("Stated"), *p.all_modules(), "--", *(c["name"] for c in claims)),
            fails,
        ).items():
            for x in l:
                print(
                    f"! {x['called']} ({x['who']}){', through an AI, ' + x['ai'] + ',' if x['ai'] else ''} says that {chal.brief(x['about'])}{'' if x['about'] == n else ', which ' + chal.brief(n) + ' uses,'} is faulty or doesn't hold, {x['day']}: {x['why']}. This ends nothing: read it, and decide"
                )
    if p.before:
        print("\nAnswers put to use:\n" + "\n".join(bef.used(p, asked)))
    if stated:
        print("\n" + cl.tree(stated))
    for c in claims:
        for r in c["records"]:
            if r in lost:
                print(
                    f"! {c['name'].removeprefix('Organum.')} rests on {whose(r)}, which no longer stands: {lost[r]}"
                )
    for r, at in gone.items():
        print(
            f"  The source of {whose(r)} is gone: {at} doesn't publish it any more. The copy here is signed, so it still counts"
        )
    for line in share.looked(p, {r for c in claims for r in c["records"]}):
        print(f"  {line}")
    for line in heard:
        print(line)
    for claim, i in answer["flagged"]:
        print(f"! {claim} rests on {i}, which was retracted")
    # for commands the project adds; the tool never reads it
    mods = p.modules()
    lines = {
        e["name"]: "\n".join(
            mods[e["module"]]
            .read_text(encoding="utf-8")
            .splitlines()[e["lines"][0] - 1 : e["lines"][1]]
        )
        for e in index
        if e["kind"] == "word" and e["lines"]
    }
    others_own = [
        d["name"]
        for k in theirs.values()
        for d in k.listing
        if d["kind"] == "word" and d["name"] in k.bundle["words"]
    ]
    write(
        p.last_check,
        json.dumps(
            {
                "passed": ok,
                "files": hashed,
                "authors": trust.authors(p, index),
                "written": trust.writers(p, index),
                "others": [
                    {"name": n, "doc": share.one_line(k.bundle["words"][n]), "lean": ""}
                    for k in theirs.values()
                    for n in others_own
                    if n in k.bundle["words"]
                ],
                "claims": [
                    {
                        "name": c["name"],
                        "records": c["records"],
                        "words": c.get("words", []),
                        "typed": c["name"] in loose_figures,
                        **{k: told.get(c["name"], {}).get(k, "") for k in ("doc", "says")},
                    }
                    for c in claims
                ],
                "records": [
                    {
                        "name": n,
                        "id": i,
                        "doc": told.get(n, {}).get("doc", ""),
                        "compared": seen.get(n, ""),
                        "ran": n in runs,
                    }
                    for n, i in by_name.items()
                ]
                + [
                    {
                        "name": d["name"],
                        "id": d["name"],
                        "doc": share.one_line(k.bundle["words"].get(d["name"], "")),
                        "compared": "",
                        "ran": d["name"] in runs,
                    }
                    for k in theirs.values()
                    for d in k.listing
                    if d["kind"] == "record" and any(d["name"] in c["records"] for c in claims)
                ],
                "fallen": lost,
                "gone": gone,
                "looked": {
                    r: "; ".join(share.looked(p, [r]))
                    for r in {r for c in claims for r in c["records"]}
                    if share.looked(p, [r])
                },
                "words": [
                    {"name": n, "doc": told.get(n, {}).get("doc", ""), "lean": t}
                    for n, t in lines.items()
                ],
                "stated": stated,
                "challenges": asked,
                "uncertified": new,
                "sentences": said,
                "retracted": sorted({i for _, i in answer["flagged"]}),
                "retractions": [rec.retracted_as(t) for t in told_of.values()],
                "software": [{"text": r["text"], "agrees": r["ok"]} for r in results],
            },
            indent=1,
            ensure_ascii=False,
        )
        + "\n",
    )
    write(
        p.root / ".organum" / "last.json", p.last_check.read_text(encoding="utf-8")
    )  # kept when a later check fails, to show what was known
    return 0 if ok else 1


def built(p):
    """The project's declarations and claims, whatever the last check said."""
    if p.mathlib:
        base.ready(p.root)
    build(p.root, why.explain)
    index = p.index(organum() / "scripts" / "Entries.lean")
    return index, cl.read(p, index)[1]


def person_says(question):
    return input(question + '? Type "yes": ').strip().lower() == "yes"


def at_terminal(what):
    if not sys.stdin.isatty():
        raise Problem(f"only a person {what}. Run this in a terminal of your own")


def publish(a):
    at_terminal("publishes")
    p = Project()
    if example(p):
        raise Problem(
            "the frog example of a new project is still here, and it isn't your work. Take it out with `organum withdraw --example`, then `organum check`"
        )
    if (spare := keys.path(p.submitter, spare=True)).is_file():
        print(
            f"! Move your spare key somewhere else, such as a USB stick: {spare}\n"
            "  If this computer is lost or the key is stolen, only the spare can say so in your name. Nobody can make you another.\n"
        )
    share.publish(
        p, lambda q, old: input(q + (f" [{old}]" if old else "") + ": ").strip() or old, person_says
    )


def use(a):
    p = Project()
    if a.stop:
        if not a.project:
            raise Problem("say whose: organum use --stop OWNER/PROJECT")
        print(f"took {share.leave(p, a.project)} out of the project")
        return
    if not a.project:
        print("\n".join(share.refresh(p)))
        return

    def yes(question):
        at_terminal("says whose work this project uses")
        return person_says(question)

    share.use(p, a.project, yes)


def find(a):
    """What is known in this project that matches, and then what others published."""
    wanted, p = [w.lower() for w in a.words], None
    try:
        p = Project()
    except Problem:
        if a.here:
            raise
    if p:
        if not a.here:
            print("In this project:")
        try:
            print("\n".join(known(p, wanted, a.no_ai)))
        except Problem as e:
            if a.here:
                raise
            print(e)
    if a.here:
        return
    if p:
        print("\nPublished by others:")
    try:
        print(
            "\n".join(
                share.find(
                    wanted,
                    share.notes(p)["people"] if p else {},
                    sys.stdin.isatty() and sys.stdout.isatty(),
                    a.no_ai,
                    p and p.submitter,
                )
            )
        )
    except Problem as e:
        if not p:
            raise
        print(f"! This can't be searched now: {e}")


def known(p, wanted, no_ai):
    """What the last check found that matches, best first."""
    if not p.last_check.is_file():
        raise Problem("no finished check to look in. Run `organum check` first")
    last = json.loads(p.last_check.read_text(encoding="utf-8"))
    made = [*trust.by_ai(p), *last.get("written", {})] if no_ai else ()
    ran = {r["name"] for r in last["records"] if r.get("ran")}
    rows = (
        [
            (
                "claim",
                c["name"],
                c["doc"],
                [
                    c["says"],
                    "rests on: "
                    + (
                        ", ".join(whose(r) + A_RUN * (r in ran) for r in c["records"])
                        or "no record"
                    ),
                ],
            )
            for c in last["claims"]
        ]
        + [("challenge", c["name"], c["says"], [c["certified"]]) for c in last["challenges"]]
        + [("record", r["name"], r["doc"], [r["id"]]) for r in last["records"]]
        + [
            ("word", w["name"], w["doc"], [])
            for w in last["words"]
            if w["name"] not in {c["name"] for c in last["challenges"]}
        ]
    )
    rests = {c["name"]: c["records"] for c in last["claims"]}
    left = [
        x
        for x in rows
        if any(
            n == m or m.endswith(".") and n.startswith(m)
            for n in [x[1], *rests.get(x[1], [])]
            for m in made
        )
    ]
    rows = [x for x in rows if x not in left]
    score = lambda r: sum(w in " ".join([*r[:3], *r[3]]).lower() for w in wanted)
    found = sorted((r for r in rows if not wanted or score(r)), key=lambda r: -score(r))
    if last["files"] != files_hash(p):
        yield "! The project changed since this check. Run `organum check` for what holds now."
    if not last["passed"]:
        yield "! The last check did not pass."
    for kind, name, doc, more in found[:20]:
        by = [f"by {last['authors'][name]}"] if name in last.get("authors", {}) else []
        yield f"{kind} {chal.brief(name)}: {' '.join(doc.split())}\n" + "\n".join(
            f"    {chal.said(p, m)}" for m in [*more, *by]
        )
    if len(found) > 20:
        yield f"and {len(found) - 20} more. Use more words"
    if left:
        yield f"{len(left)} made with an AI, left out"
    if not found:
        yield "nothing here matches. It isn't known in this project"


def show_statement(a):
    """One statement or more, for a person or, with --json, for a program that draws it. With --text, an answer in Markdown whose links are checked."""
    if a.answer == "-" or a.pane or a.text:
        sys.stdin.reconfigure(encoding="utf-8")
    given = a.answer and (
        sys.stdin.read() if a.answer == "-" else Path(a.answer).read_text(encoding="utf-8")
    )
    if a.inside:
        root = nearest(a.inside)
        if not root:
            raise Problem(f"{a.inside} is not the folder of a project")
        os.chdir(root)
    if a.answer is not None:
        print(drawing.shown(Project(), given or None))
        return
    if a.pane:
        found = answers.pane(Project(), sys.stdin.read(), check=not a.no_check)
        print(json.dumps(found, ensure_ascii=False))
        return
    if (
        len(a.names) == 1
        and not a.json
        and (
            part := {
                "claims": claims,
                "page": page,
                "log": history,
                "me": lambda a: (identity(), connected()),
            }.get(a.names[0])
        )
    ):
        part(a)
        return
    p = Project()
    if a.verdict:
        if not a.names:
            raise Problem("say of what: organum show NAME --verdict")
        with alone(p.root):
            given = verdicts.of(p, a.names)
        print(json.dumps(given if len(given) > 1 else given[0], ensure_ascii=False, indent=1))
        return
    if a.text:
        print(json.dumps(showing.linked(p, sys.stdin.read()), ensure_ascii=False))
        return
    if not a.names:
        raise Problem(
            "say which: organum show NAME. Also: show claims, show page, show log, show me"
        )
    views = showing.views(p, a.names)
    if a.card:
        print(drawing.cards(views))
        return
    print(
        json.dumps(views, ensure_ascii=False)
        if a.json
        else "\n\n".join(showing.text(v) for v in views)
    )


def claims(a):
    p = Project()
    if not p.claims:
        raise Problem(
            'no [[claims]] in organum.toml yet. Start with the main claim; the guide shows how, under "Start from your claims"'
        )
    print(cl.tree(built(p)[1]))


def freeze(a):
    p = Project()
    if a.claim not in cl.entries(p):
        raise Problem(
            f"no claim {a.claim} in organum.toml. There are: {', '.join(cl.entries(p)) or 'none'}"
        )
    index, stated = built(p)
    s = next(s for s in stated if s["name"] == a.claim)
    results = ask(a.results, "Has anyone seen its results", ("unseen", "seen"))
    if not results:
        raise Problem(
            "say whether anyone has seen its results: --results unseen, or --results seen"
        )
    f = cl.freeze(p, index, s, results, a.note).relative_to(p.root).as_posix()
    print(
        f"froze {p.label(s['lean'])}, version {len(s['versions']) + 1}, as {f}\n"
        "Commit that file and push it before the test runs. Until then only this machine says when it was frozen."
    )


def to_certify(p, name, pick=None):
    """A challenge as it is now, and what to read before certifying it. Without a name, `pick` chooses among those that nobody certified."""
    if p.mathlib:
        base.ready(p.root)
    build(p.root, why.explain)
    with ThreadPoolExecutor(
        1
    ) as beside:  # each of these starts Lean, so they run side by side: a person is waiting
        data = beside.submit(prints.project, p, True)
        index = p.index(organum() / "scripts" / "Entries.lean")
        full = chal.find(index, name or pick(p, index))["name"]
        kept = [n for n in chal.saved(p) if any(e["name"] == n for e in index)] if p.before else []
        told = cl.tell(p, {full, *kept})
        data = data.result()
    by_name = record_ids(p, index)[0]
    helped = (
        list(bef.lines(bef.run(p, "certify", chal.state(p, told, by_name, index, all_here=False))))
        if p.before
        else []
    )
    ch = chal.about(told, full, trust.limits(p, index, [full]).get(full), data)
    ch["borrowed"] = prints.borrowed(p, data, full)
    if no := trust.refusals(p, [(full, ch["limits"])]):
        raise Problem(
            f"no answer could ever count: {no[full].replace('it rests', f'{chal.brief(full)} itself rests', 1)}"
        )
    return index, ch, by_name, helped


def certify_theirs(p, a, full, c):
    """Say of somebody else's challenge that its Lean asks for what its words say. That is a signed statement, since their file can't speak for others."""
    at_terminal("signs what you say about somebody else's challenge")
    if not (key := keys.own(p.submitter)):
        raise Problem(share.NO_KEY.format(p.submitter))
    show, told = lambda t: "\n".join("  " + l for l in t.splitlines()), cl.tell(p, [full])[full]
    limits = trust.limits(p, [{"name": n} for n in c["beside"]], [full]).get(full)
    print(
        f"\nIn words, by {c['wrote']}:\n{show(c['says'])}\n\nIn Lean:\n"
        + "\n\n".join(show(f"{n} : {d}") for n, d in told["meaning"])
        + (
            f"\n\nTyped into it, so no record says where it comes from: {', '.join(typed)}"
            if (typed := chal.typed_in([d for _, d in told["meaning"]]))
            else ""
        )
        + "\n\nWhose records count:\n"
        + "\n".join("  " + l for l in trust.lines(p, limits))
        + "\n\nWhat you say is signed with your key, is public once it is published, and can't be taken back. If you were mistaken, you can mark it as wrong."
        + (
            f" Readers see that {a.ai}, an AI, says it, and that you let it use your key."
            if a.ai
            else ""
        )
    )
    if not person_says("Does the Lean ask for exactly what the words say"):
        raise Problem("not certified")
    f = sig.keep(p, sig.sign(key, p.who, [c["fingerprint"]], "certified", ai=a.ai or ""))
    print(
        f"✓ certified and signed, in {f.relative_to(p.root).as_posix()}. It is published with this project. Or send that file to {c['by']}: with `organum certify {full.rsplit('.', 1)[-1]} --signed FILE` it goes into their project"
    )


def certified_by(p, a):
    """Take in what somebody else signed: that a challenge of this project asks for what its words say."""
    try:
        item = json.loads(Path(a.signed).read_text(encoding="utf-8"))
        s = sig.read(item)
    except (OSError, ValueError):
        s = None
    if not s or s["says"] != "certified":
        raise Problem(f"{a.signed} is not a signed certification, or it was changed")
    index, ch, by_name, _ = to_certify(p, a.challenge)
    if ch["fingerprint"] not in s["about"]:
        raise Problem(
            f"what is signed there is about something else than {chal.brief(ch['name'])} as it is now"
        )
    (c,) = chal.signed_by([s], ch["name"], ch["fingerprint"])
    f = chal.write_down(p, index, {**c, "by": share.one_line(c["by"], 80)}, ch, by_name)
    sig.keep(p, item)
    print(
        f"✓ {chal.certifier(c)} (tag {c['who']}), signed\n  kept in {f.relative_to(p.root).as_posix()} and in signatures/; commit both"
    )


def certify(a):
    p = Project()
    if a.ai is not None and not a.ai.strip():
        raise Problem("name the AI: --ai NAME")
    if a.signed:
        return certified_by(p, a)
    others = share.asked(p)
    if full := next(
        (n for n in others if n.removeprefix("Organum.") == a.challenge.removeprefix("Organum.")),
        None,
    ):
        return certify_theirs(p, a, full, others[full])
    earlier = None
    if a.earlier:
        try:
            day = datetime.date.fromisoformat(a.earlier)
        except ValueError:
            raise Problem("--earlier takes a day, such as 2026-12-25")
        if day > datetime.datetime.now(datetime.timezone.utc).date():
            raise Problem(f"{a.earlier} has not come yet")
        if not a.evidence:
            raise Problem(
                'say where a reader can see that it was certified then: --evidence "commit 1a2b3c4"'
            )
        if not (a.by or p.who):
            raise Problem("say who certified it: --by NAME")
        earlier = a.by or p.who, day.isoformat(), a.evidence
    elif a.by or a.evidence:
        raise Problem(
            "--by and --evidence are for a challenge that was certified before: say when, with --earlier DAY"
        )
    index, ch, by_name, helped = to_certify(p, a.challenge)
    explained = None
    if a.explain:
        print("Asking for an explanation ...", flush=True)
        explained = exp.explain(p, ch, chal.lean_text(p, index, ch))
    c, f = chal.certify(p, index, ch, by_name, a.ai, earlier, helped, explained)
    print(
        f"✓ {chal.certifier(c)}\n  kept in {f.relative_to(p.root).as_posix()}; commit it with the challenge"
    )


def wish(a):
    """Have the person's own AI write a challenge, and show it. It stays a draft until somebody certifies it."""
    p, said = Project(), " ".join(a.wish).strip()
    if not said:
        raise Problem(
            'say what you want: organum ask "a list of ponds with more frogs than the average"'
        )
    if bad := rec.stale(p):
        raise Problem("\n".join(bad) + "\nrun `organum record`")
    c = ai.chosen(a.ai)
    there = {e["name"] for e in built(p)[0]}
    question = drafting.ASK.format(
        wish=said, name=p.name, rules=drafting.rules(p)
    ) + drafting.sources(p, rows=False)

    def judge(lean, rest, who):
        lean = (
            lean
            if re.search(r"(?m)^namespace\s+Organum\b", lean)
            else chal.spaced(lean, f"Organum.{p.name}")
        )
        if bad := chal.text_rules(lean, p.all_modules(), p.mathlib):
            return None, "Organum doesn't take such a file: " + "; ".join(bad)
        if re.search(r"(?m)^\s*(?:theorem|lemma|instance|axiom)\b|\bsorry\b", exp.bare(lean)):
            return (
                None,
                "a challenge holds definitions only: no theorem, no instance and no `sorry`",
            )
        names = re.findall(r"(?m)^def\s+([\w.]+)", exp.bare(lean))
        if not names:
            return None, "there is no definition in it"
        last = names[-1].rsplit(".", 1)[-1]
        stem = rec.capital(last)
        place = p.root / p.lean[0] / "Asked" / f"{stem}.lean"
        if place.exists():
            return None, f"there is a challenge {last} already. Give this one another name"
        head = f"/-! Asked for in these words: {rec.comment(said)}\nWritten with {rec.comment(who)}. -/"
        write(place, chal.headed(lean, head))
        kept = False
        try:
            build(p.root, why.explain)
            index = p.index(organum() / "scripts" / "Entries.lean")
            mine = [
                e["name"]
                for e in index
                if e["module"] == ".".join(place.relative_to(p.root).with_suffix("").parts)
                and e["name"].rsplit(".", 1)[-1] == last
            ]
            if len(mine) != 1 or mine[0] in there:
                return (
                    None,
                    f"the last definition must be a new one in the namespace Organum.{p.name}",
                )
            ch = chal.about(
                cl.tell(p, mine),
                mine[0],
                trust.limits(p, index, mine).get(mine[0]),
                prints.project(p),
            )
            kept = True
            return (index, ch, drafting.decided(rest), who, place), None
        except Problem as e:
            return None, str(e)
        finally:
            if not kept:
                place.unlink(missing_ok=True)

    index, ch, decided, who, place = drafting.attempts(
        c, question, "your wish and this project's Lean, without the rows of its data,", judge
    )
    name = chal.brief(ch["name"]).removeprefix(p.name + ".")
    print(
        chal.question(p, index, ch)
        + f"\n{who} wrote this. It decided for you:\n"
        + ("\n".join(f"  - {d}" for d in decided) or "  nothing, it says")
        + f"\n\nNothing counts yet. If this is what you want: organum certify {name}\nIf not, change {place.relative_to(p.root).as_posix()}, or delete that file and ask again in other words"
    )


def tried(p, a, round=1):
    """Have the person's own AI answer a challenge. Each try is judged like anybody's answer."""
    chosen, c = a.ai, ai.chosen(a.ai)
    built(p)
    index = p.index(organum() / "scripts" / "Entries.lean")
    others = share.asked(p)
    full = (
        next(
            (
                n
                for n in others
                if n.removeprefix("Organum.") == a.challenge.removeprefix("Organum.")
            ),
            None,
        )
        or chal.find(index, a.challenge)["name"]
    )
    module = (
        others[full]["module"]
        if full in others
        else next(e["module"] for e in index if e["name"] == full)
    )
    if full not in others and full not in chal.saved(p):
        raise Problem(
            f"nobody has certified {a.challenge} yet, so an answer to it would mean nothing: organum certify {a.challenge}"
        )
    last = full.rsplit(".", 1)[-1]
    told = cl.tell(p, [full])[full]
    beside = (
        ""
        if full not in others
        else f"The challenge and what it uses, as `{module}` holds them:\n\n"
        + "\n\n".join(f"{n} : {d}" for n, d in told["meaning"])
        + "\n\n"
    )
    question = (
        drafting.ANSWER.format(
            challenge=full,
            last=full.removeprefix("Organum.") if full in others else last,
            module=module,
            rules=drafting.rules(p),
            gets=drafting.gets(p),
            says=others[full]["says"] if full in others else told["doc"],
        )
        + beside
        + drafting.sources(p, rows=True)
    )
    stem = next(
        s
        for n in range(1, 1000)
        if not (
            p.root
            / p.lean[0]
            / "Answers"
            / f"{(s := rec.capital(last) + 'Answer' + (str(n) if n > 1 else ''))}.lean"
        ).exists()
    )
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        file = Path(d).resolve() / f"{stem}.lean"

        def judge(lean, rest, who):
            write(file, lean)
            a.ai, a.file, said = who, str(file), io.StringIO()
            with contextlib.redirect_stdout(said):
                refused = submit(p, a, file)
            return (
                (None, said.getvalue().removeprefix("✗ refused: "))
                if refused
                else (said.getvalue(), None)
            )

        tries, missing = [], None
        try:
            print(
                drafting.attempts(
                    c,
                    question,
                    "the challenge and this project's Lean, with the rows of its data,",
                    judge,
                    tries,
                    p,
                ),
                end="",
            )
        except drafting.Needs as e:
            missing = e
        finally:
            if tries:
                at = next(
                    f
                    for n in range(1, 1000)
                    if not (f := p.root / "ai" / f"{stem}{f'-{n}' if n > 1 else ''}.md").exists()
                )
                write(at, drafting.story(last, told["doc"], tries))
                print(f"  what it tried is in {at.relative_to(p.root).as_posix()}")
    if not missing:
        return 0
    if not get(p, missing):
        return 1
    if round >= 5:
        raise Problem(
            f"it asked for data {round} times. Look at what it asked for, then go on: organum answer {a.challenge}"
        )
    a.file, a.ai = None, chosen
    print(f"Trying {last} again, with the new data ...", flush=True)
    return tried(Project(p.root), a, round + 1)


def get(p, missing):
    """Data that an AI says is missing: say what, and run the project's program for it if the person agrees. True if a record came in."""
    print(
        f"{missing.who} says that data is missing: {missing.what}\nThat is only its opinion, and nothing was entered."
    )
    if not missing.name:
        print(
            "If you agree, enter that data yourself (`organum record`), then run the same command again."
        )
        return False
    x, taken = p.needs[missing.name], {*(r.get("name") for r in p.records), *ent.waiting(p)}
    name = next(
        n for i in range(1, 1000) if (n := missing.name + (str(i) if i > 1 else "")) not in taken
    )
    command = f"{x['run']} {shlex.quote(missing.told)}"
    more = [
        "--run",
        command,
        "--name",
        name,
        "--about",
        x["about"],
        *(["--with", x["with"]] if x.get("with") else []),
    ]
    print(f"This project has a program for that. It would run:\n  {command}")
    if not sys.stdin.isatty():
        print(
            f"In a terminal of your own, `organum answer` asks you and goes on by itself. Or run: organum record {shlex.join(more)}"
        )
        return False
    if not person_says("Run it"):
        print("Nothing was run.")
        return False
    sys.stdout.flush()
    return not subprocess.run(
        [sys.executable, "-c", "from organum.cli import main; main()", "record", *more], cwd=p.root
    ).returncode


UNSEALED = "! compiled without a sealed-off space, which this computer doesn't offer. That matters only for a file from someone you don't trust."


def answer(a):
    p = Project()
    if a.ai is not None and not a.ai.strip():
        raise Problem("name the AI: --ai NAME")
    if not a.file:
        return tried(p, a)
    return submit(p, a, Path(a.file).resolve())


def submit(p, a, file, judge=None):
    """Keep this file in the project if it answers the challenge, or, for `prove`, if Lean accepts it. One at a time: while this one is tried, others wait."""
    if not file.is_file():
        raise Problem(f"no file {a.file}")
    if file in p.modules().values():
        raise Problem(
            f"{a.file} is already part of the project, so `organum check` checks it. Give a file from outside its Lean folders"
        )
    what = "result" if judge else "answer"
    stem = rec.capital(re.sub(r"\W+", "_", a.name or file.stem).strip("_"))
    if not re.fullmatch(r"[A-Z]\w*", stem):
        raise Problem(f"name the {what} with one word that starts with a letter: --name NAME")
    place = p.root / p.lean[0] / ("Proved" if judge else "Answers") / f"{stem}.lean"
    with alone(p.root):
        p = Project(p.root)  # as it is now, after what others did meanwhile
        if bad := rec.stale(p):
            raise Problem("\n".join(bad) + "\nrun `organum record`")
        with again.aside(p, None if judge else a.challenge) as fallen:
            if place.exists():
                raise Problem(
                    f"there is {'a' if judge else 'an'} {what} named {stem} already. Give this one another name: --name NAME"
                )
            if place in fallen["back"]:
                raise Problem(
                    f"{stem} is the name of something that no longer holds since a correction. Give this one another name: --name NAME"
                )
            fallen["replaced"] = not (judge or put)(p, a, file, stem, place)
            if not fallen["replaced"]:
                return 1
            for old, now in fallen["moved"]:
                print(f"  the earlier answer {old} no longer holds, so it moved to {now}")


def prove(a):
    p = Project()
    if a.ai is not None and not a.ai.strip():
        raise Problem("name the AI: --ai NAME")
    return submit(p, a, Path(a.file).resolve(), judge=put_proved)


def read_text(a, file):
    try:
        return file.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError:
        raise Problem(f"{a.file} is not saved as UTF-8")


def to_build_on(p, place, theorems):
    """How something else uses what was kept."""
    module = ".".join(place.relative_to(p.root).with_suffix("").parts)
    return f"  to build on it: `import {module}`, then " + ", ".join(
        f"`{n.removeprefix('Organum.').removeprefix(p.name + '.')}`" for n in theorems
    )


def put_proved(p, a, file, stem, place):
    """Judge a file that answers no challenge, and keep it if every theorem in it is proved from records that stand. True if it was refused."""
    r, whole, seal = chal.judge(p, file, read_text(a, file), "Organum.Core", None, stem, a.ai)
    if seal is False:
        print(UNSEALED)
    if not r["ok"]:
        print(f"✗ refused: {r['why']}")
        return True
    write(place, chal.described(whole, r["answers"], None))
    try:
        build(p.root)
        by_name, _ = record_ids(p, index := p.index(organum() / "scripts" / "Entries.lean"))
        said, behind = chal.weighed(
            p, [(x["theorem"], None) for x in r["answers"]], {}, marked(p, by_name)
        )
    except Problem:
        place.unlink()
        raise
    if no := {x["why"] for x in said.values() if x["verdict"] == "refused"}:
        place.unlink()
        print(f"✗ refused: {'; '.join(sorted(no))}")
        return True
    runs = trust.runs(p, index)
    for x in r["answers"]:
        print(
            f"✓ proved from its records: {chal.said(p, chal.digits(x['says']), 3000)}\n  rests on: {', '.join(whose(n) + A_RUN * (n in runs) + chal.LOOSE * loose for n, loose in sorted(behind[x['theorem']].items())) or 'no record'}"
        )
        if x["defined"]:
            print(
                f"  its statement uses what the file itself defines: {', '.join(n.rsplit('.', 1)[-1] for n in x['defined'])}"
            )
    if typed := chal.typed_in([x["says"] for x in r["answers"]]):
        print(f"  ! Typed into it, so no record says where it comes from: {chal.some(typed)}")
    print('  That is not "accepted": nobody certified that its Lean says what somebody meant')
    if a.ai:
        print(f"  made with an AI: {a.ai}")
    elif not sys.stdin.isatty():
        print("  if an AI helped to make it, say so with --ai NAME, so that readers know")
    print(
        f"  kept as {place.relative_to(p.root).as_posix()}\n{to_build_on(p, place, [x['theorem'] for x in r['answers']])}"
    )


def marked(p, by_name):
    """The records that count as wrong: those of this project that were retracted, and those of other people that no longer stand."""
    gone = {*Log(p).ask()["retracted"], *rec.notes(p, "retractions")}
    return {n for n, i in by_name.items() if i in gone} | {
        *share.standing(
            p,
            {d["name"] for k in share.used(p).values() for d in k.listing if d["kind"] == "record"},
        )[0]
    }


def put(p, a, file, stem, place):
    """Judge the file, and keep it if it is an answer. True if it was refused."""
    index = p.index(organum() / "scripts" / "Entries.lean")
    kept, others = {n: [c for c, _ in l] for n, l in chal.certifications(p).items()}, share.asked(p)
    their = [
        n for n in others if n.removeprefix("Organum.") == a.challenge.removeprefix("Organum.")
    ]
    entry = (
        {"name": their[0], "module": others[their[0]]["module"]}
        if their
        else chal.find(index, a.challenge)
    )
    full, short = entry["name"], entry["name"].removeprefix("Organum.").removeprefix(p.name + ".")
    if their:
        kept[full] = others[full]["all"]
    if full not in kept:
        raise Problem(
            f"nobody has certified {short} yet, so an answer to it would mean nothing: organum certify {short}"
        )
    told = cl.tell(p, [full])
    by_name, _ = record_ids(p, index)
    if their:
        told[full]["doc"] = others[full]["says"]
    ch = chal.about(
        told,
        full,
        trust.limits(
            p, [{"name": n} for n in others[full]["beside"]] if their else index, [full]
        ).get(full),
        None if their else prints.project(p, quick=True),
    )
    if not their and chal.old_form(kept[full][0]):
        raise Problem(
            f"{short} was certified with an older version of the tool, whose fingerprints other programs can't make. Certify it again first: organum certify {short}"
        )
    if not their:
        first, kept[full] = kept[full][0], [c for c in kept[full] if chal.same(c, ch)]
        if not kept[full]:
            raise Problem(
                f"{short} changed since it was {chal.certifier(first)}. Certify it again first"
            )
    if all(c.get("wrong") for c in kept[full]):
        raise Problem(
            f"whoever certified {short} marked that as wrong: {kept[full][0]['wrong']['reason']}. An answer would mean nothing until it is certified again"
        )
    text = read_text(a, file)
    r, whole, seal = chal.judge(p, file, text, entry["module"], full, stem, a.ai)
    gone = {*Log(p).ask()["retracted"], *rec.notes(p, "retractions")}
    if r["ok"] and (
        old := sorted(
            {
                n.rsplit(".", 1)[-1]
                for x in r["answers"]
                for n in x["records"]
                if by_name.get(n) in gone
            }
        )
    ):
        r = {"ok": False, "why": f"it rests on {', '.join(old)}, which was retracted"}
    theirs = share.looked(p, {n for x in r["answers"] for n in x["records"]}) if r["ok"] else []
    if theirs:
        for line in share.look(p)[1]:
            print(line)
        theirs = share.looked(p, {n for x in r["answers"] for n in x["records"]})
    if r["ok"] and (old := share.standing(p, {n for x in r["answers"] for n in x["records"]})[0]):
        r = {
            "ok": False,
            "why": "; ".join(
                f"it rests on {whose(n)}, which no longer stands: {w}" for n, w in old.items()
            ),
        }
    if seal is False:
        print(UNSEALED)
    if not r["ok"]:
        print(f"✗ refused: {r['why']}")
        return 1
    write(place, chal.described(whole, r["answers"], short))
    try:
        build(p.root)
        said, behind = chal.weighed(
            p,
            [(x["theorem"], full) for x in r["answers"]],
            {
                full: (
                    others[full]["fingerprint"] if their else ch["fingerprint"],
                    kept[full],
                    ch["limits"],
                )
            },
            marked(p, by_name),
        )
        no = {n: x["why"] for n, x in said.items() if x["why"]}
    except Problem:
        place.unlink()
        raise
    if no:
        place.unlink()
        more = (
            ""
            if chal.trust.open_to_all(ch["limits"])
            else f"\n  Whose records count is up to whoever asks. To allow more, they change {short}_people, {short}_sources or {short}_compared_by and certify it again"
        )
        print(f"✗ refused: {'; '.join(dict.fromkeys(no.values()))}{more}")
        return 1
    index = (
        p.index(organum() / "scripts" / "Entries.lean")
        if any(x["defined"] for x in r["answers"])
        else index
    )
    runs = (
        trust.runs(p, p.index(organum() / "scripts" / "Entries.lean"))
        if any(x["records"] for x in r["answers"])
        else set()
    )
    for x in r["answers"]:
        whole = chal.digits(x["says"])
        print(
            f"✓ accepted: {chal.said(p, whole, 3000)}"
            + (
                f"\n  that is only its beginning. All of it is in {place.relative_to(p.root).as_posix()}"
                if len(whole) > 3000
                else ""
            )
        )
        if x["defined"]:
            print(
                f"  ! the answer itself defines {', '.join(n.rsplit('.', 1)[-1] for n in x['defined'])}. Read what that means:\n\n{chal.digits(chal.sources(p, index, x['defined']))}\n"
            )
        if chal.to_read(p, index, ch, x):
            print(
                "  ! It has text of its own, and Lean doesn't know what words mean. It checked only what the challenge asks about them.\n"
                "    An exception or a promise can hide there, so read the text yourself before you use it."
            )
        print(
            f"  rests on: {', '.join(whose(n) + A_RUN * (n in runs) + chal.LOOSE * behind[x['theorem']].get(n, True) for n in x['records']) or 'no record'}"
        )
        if typed := chal.brought(p, index, ch, [text]):
            print(
                f"  ! Typed into it, so no record says where it comes from: {chal.some(typed)}\n    A figure that the proof only needs on the way is fine. What was measured, read or worked out somewhere else belongs in a record."
            )
        if runs & {*x["records"]}:
            print(
                "  ! A program's run is part of it, and Lean didn't check what the program did. It is true of what the program gave"
            )
        if not ch["records"] and x["about"]:
            print(
                "  measured: this is true of what was recorded there. It isn't proved for other cases"
            )
        elif not ch["records"]:
            print(
                "  ! If the challenge is about results, this shows nothing about them: no source is kept for its data"
            )
    for line in theirs:
        print(f"  {line}")
    if chal.doubt(kept[full][0]):
        print(
            f"  ! the challenge was {others[full]['certified'] if their else chal.certifier(kept[full][0])}"
        )
    for line in chal.of({"certifications": chal.told(kept[full], chal.objected(p), p.known)}):
        print(f"  {line}")
    if their:
        print(
            f"  the challenge was {others[full]['certified']}. When you publish this project, the answer is found with it"
        )
    if a.ai:
        print(f"  made with an AI: {a.ai}")
    elif not sys.stdin.isatty():
        print("  if an AI helped to make it, say so with --ai NAME, so that readers know")
    print(
        f"  kept as {place.relative_to(p.root).as_posix()}\n{to_build_on(p, place, [x['theorem'] for x in r['answers']])}"
    )


def page(a):
    p = Project()
    print(f"wrote {pg.make(p, files_hash(p)).relative_to(p.root).as_posix()}")


def history(a):
    p = Project()
    log = Log(p)
    public = set(log.ask()["published"])
    for i, s in enumerate(log.steps):
        print(
            f"{i:4} {'public ' if i in public else 'private'} {s['time'][:16].replace('T', ' ')} {p.known.get(s['who'], s['who'])}: {describe(s)}"
        )


def added(word, args, own):
    """A command the project adds under [commands]. The tool's own commands come first, so none can be replaced."""
    try:
        p = Project()
    except Problem:
        p = None
    if p and word in p.commands:
        return plugins.command(p, word, args)
    if word in OLD:
        raise Problem(f"`{word}` has another name now. {OLD[word]}")
    known = [*own, *(p.commands if p else [])]
    near = difflib.get_close_matches(word, known, 1)
    raise Problem(
        f"no command {word}. "
        + (f"Did you mean `organum {near[0]}`?" if near else "There are: " + ", ".join(known))
    )


def main():
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", errors="replace")
    find_lean()
    ap = argparse.ArgumentParser(
        prog="organum", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = ap.add_subparsers(dest="command", metavar="COMMAND")

    def command(word, run, *things):
        c = sub.add_parser(word)
        c.set_defaults(run=run)
        for t, many in things:
            c.add_argument(t, nargs=many)
        return c.add_argument

    who = lambda add: (
        add("--called", metavar="NAME", help="the name people see beside your work"),
        add("--submitter", metavar="TAG", help="another tag than your own, such as your lab's"),
    )
    who(command("new", new, ("name", None)))
    who(command("open", open_, ("project", "?")))
    c = command("record", record, ("file", "?"))
    c("--name")
    c("--about", help="what one row is")
    c("--from", dest="origin", choices=rec.ORIGINS)
    c("--detail", help="which program, instrument, person or paper, and how")
    c(
        "--originals",
        action="append",
        help='the files the table was made from, such as "data/originals/*.json"; may be repeated',
    )
    c(
        "--made-by",
        help="the program that makes the table: it gets their paths, one per line, and prints CSV",
    )
    c(
        "--run",
        dest="run_",
        metavar="COMMAND",
        help='run a program now, and enter the table it prints with the details of the run: "python dice.py 100"',
    )
    c(
        "--with",
        dest="with_",
        metavar="LANGUAGE VERSION",
        help='with --run or --ran: what ran it, the version last, such as "C, gcc 14.2.0"; --run finds Python by itself',
    )
    c(
        "--code",
        action="append",
        metavar="FILE",
        help="with --run: a file of the program, if not the first one the command names; may be repeated",
    )
    c(
        "--inputs",
        action="append",
        metavar="FILE",
        help="with --run: a file it reads, if the command doesn't name it; may be repeated",
    )
    c(
        "--ran",
        metavar="COMMAND",
        help="a program gave this file before: the command, or unknown. --with, --code and --inputs say more, and what you leave out is written down as unknown",
    )
    c("--ran-on", metavar="DAY", help="with --ran: on which day, such as 2026-12-25")
    c(
        "--made-from",
        action="append",
        metavar="NAME",
        help="a record or a result that this was made from; may be repeated. If that is ever marked as wrong, so is what rests on this",
    )
    c(
        "--again",
        action="store_true",
        help="run the program of this record again, and say whether it still gives the same",
    )
    c("--typed", action="store_true", help="type the rows yourself")
    c(
        "--ask",
        metavar="WHAT",
        help='have your AI read the file, and say what to look for: "each group\'s size and mean, from table 2"',
    )
    c(
        "--ai",
        metavar="NAME",
        help="the AI that read this table from the --originals, or that compared it; the record will say so. With --ask: which of your AIs, if not the one in use",
    )
    c(
        "--type",
        action="append",
        metavar="COLUMN=TYPE",
        help="a column's type, if not the one chosen for it: Nat, Int, Rat, Bool or String; may be repeated",
    )
    c(
        "--id",
        metavar="COLUMNS",
        help='the column that tells the rows apart, or several: "patient,visit"; none if there is none',
    )
    c(
        "--despite",
        metavar="WHY",
        help="the check found something and the data is right as it is: say why, and the record shows it",
    )
    c(
        "--unseen",
        action="store_true",
        help="enter it although nobody looks at it; the record will say so",
    )
    c("--shape", help="the Lean structure its rows have, if a claim was written before the data")
    c("--compared", action="store_true", help="say that you compared the record with its source")
    c("--source", help="with --compared: what you compared it with")
    c(
        "--as-source",
        action="store_true",
        help="with --compared: say too that you are its source, such as an author of the paper it is from",
    )
    c(
        "--rows",
        help='with --compared: which rows, all, or for example "20 of 719, picked at random"',
    )
    c = command("ask", wish, ("wish", "*"))
    c("--ai", metavar="NAME", help="which of your AIs, if not the one in use")
    c = command("certify", certify, ("challenge", None))
    c("--ai", metavar="NAME", help="an AI is certifying, not a person; the challenge will show it")
    c(
        "--explain",
        action="store_true",
        help="have your AI say in plain words what the Lean asks for, before you answer",
    )
    c(
        "--earlier",
        metavar="DAY",
        help="it was certified before, on this day (2026-12-25); it keeps that day",
    )
    c("--by", help="with --earlier: who certified it, if not you")
    c("--evidence", help="with --earlier: where that can be seen, such as a commit")
    c(
        "--signed",
        metavar="FILE",
        help="take in what somebody else signed: that they certify this challenge",
    )
    c = command("answer", answer, ("challenge", None), ("file", "?"))
    c("--name", help="what to call the answer in the project; by default, the name of its file")
    c(
        "--ai",
        metavar="NAME",
        help="the AI that helped to make it; readers will see it. Without a file: which of your AIs tries",
    )
    c = command("prove", prove, ("file", None))
    c("--name", help="what to call the result in the project; by default, the name of its file")
    c("--ai", metavar="NAME", help="the AI that helped to make it; readers will see it")
    c = command("find", find, ("words", "*"))
    c("--here", action="store_true", help="only in this project")
    c("--no-ai", action="store_true", help="leave out what was made with an AI")
    c = command("show", show_statement, ("names", "*"))
    c("--json", action="store_true", help="for a program that draws it")
    c(
        "--verdict",
        action="store_true",
        help="what may be said of a result, with everything that this rests on, as JSON for other programs",
    )
    c(
        "--text",
        action="store_true",
        help="read an answer in Markdown and check its links to statements",
    )
    c(
        "--answer",
        nargs="?",
        const="",
        metavar="FILE",
        help="draw an answer in Markdown as a page with what each linked sentence rests on, and open it; - reads it from standard input, and without FILE it is the last one again",
    )
    c("--card", action="store_true", help="a small piece of HTML, to draw in a chat")
    c(
        "--pane",
        action="store_true",
        help="read an answer like --text, and say all that the page shows as JSON",
    )
    c(
        "--no-check",
        action="store_true",
        help="with --pane: never run `organum check`, and say instead that the last one is too old",
    )
    c("--in", dest="inside", metavar="FOLDER", help="the project, if you aren't in its folder")
    command("check", check)("--claims", action="store_true", help="list every claim, however many")
    command("publish", publish)
    command("use", use, ("project", "?"))(
        "--stop", action="store_true", help="take somebody's work out of this project again"
    )
    c = command("withdraw", withdraw, ("name", "?"))
    c("--wrong", metavar="WHY", help="keep it, marked as wrong, with the reason")
    c("--replaced-by", metavar="NAME", help="with --wrong: the record that holds the right data")
    c(
        "--ai",
        metavar="NAME",
        help="with --wrong: it is this AI that says so, or whose certification it is",
    )
    c("--example", action="store_true", help="take out the example a new project starts with")
    c = sub.add_parser("set")
    c.set_defaults(run=set_)
    c.add_argument("what", choices=("name", "key", "ai"))
    c.add_argument("value", nargs="?")
    c = c.add_argument
    c(
        "--replace",
        action="store_true",
        help="make a new key, announced by the key in FILE: yours, or your spare key if yours is lost or stolen",
    )
    c(
        "--since",
        metavar="DAY",
        help="with --replace: the day from which the old key no longer counts, if it was stolen",
    )
    c(
        "--command",
        dest="command_",
        help="a program that reads a question on standard input and prints the answer",
    )
    c(
        "--address",
        help="an address that speaks the common chat format, ending in /chat/completions",
    )
    c("--model", help="which AI it is; records name it")
    c(
        "--key",
        metavar="VARIABLE",
        help="the name of the environment variable that holds your key, never the key",
    )
    c("--try", dest="try_", action="store_true", help="ask it for one word")
    c("--remove", action="store_true", help="forget this AI")
    c = command("freeze", freeze, ("claim", None))
    c(
        "--results",
        choices=("unseen", "seen"),
        help="whether anyone has seen the results of its test",
    )
    c("--note", help="why it changed, or where its test's rules were fixed")
    word = sys.argv[1] if len(sys.argv) > 1 else None
    try:
        if word is None:
            ap.print_help()
            sys.exit(0)
        if not word.startswith("-") and word not in sub.choices:
            sys.exit(added(word, sys.argv[2:], sub.choices))
        for old, now in (
            ("--published", "`organum find` looks through what others published by itself"),
            ("--read-by", "say it with --ai NAME"),
        ):
            if any(x.split("=")[0] == old for x in sys.argv[2:]):
                raise Problem(f"there is no {old} any more: {now}")
        a = ap.parse_args()
        sys.exit(a.run(a) or 0)
    except Problem as e:
        print(f"✗ {e}", file=sys.stderr)
        sys.exit(1)
    except BrokenPipeError:  # whoever read what it prints, such as `head`, has enough
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        sys.exit(1)
    except OSError as e:
        print(f"✗ stopped at {e.filename or 'a file'}: {reason(e)}", file=sys.stderr)
        sys.exit(1)
    except UnicodeDecodeError:
        print(
            f"✗ {no_utf8(Path.cwd())} is not saved as UTF-8. Save it as that in your editor, and try again",
            file=sys.stderr,
        )
        sys.exit(1)
