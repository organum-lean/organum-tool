"""A closed project in a Claude Code session in the cloud, which a person can start and answer from a phone. The repository itself holds the
hooks and the server (`organum-claude --connector 3`), since such a session loads no plugin from a repository.

What the person certifies stands on a page in the repository, made by this software. At its end is a number. `yes NAME NUMBER`, typed in the session,
certifies it: the hook gets the person's own words before the AI does. `leave NAME` leaves a question to the AI. The AI never sees the numbers."""

import hashlib
import os
import re
import secrets
import shutil
import subprocess
import urllib.parse
from pathlib import Path

from . import closed, team
from .gate import Down

PAGES = "to-certify"
BIG = 20_000_000  # a larger file isn't kept on GitHub, nor is what `fetch` brought (files/), which can be many gigabytes. Their fingerprints are kept, so they can be fetched again
SAID = re.compile(r"\s*(?:(yes)\s+(\w+)\s+(\d{6})|(leave)\s+(\w[\w ,]*))\s*[.]?\s*", re.I)


def passed(tool, call=None):
    """Whether the hook let this very call through, so that the server knows that the hook is at work: without it Claude would have its other tools too. Gives the id of
    the sub-agent that asks, "" for the main session, or None. Claude Code names each call the same to the hook and to the server, and no AI can choose that name."""
    f = closed.P / ".organum" / "passed" / f"{closed.TOOLS}{tool} {call}"
    if call and f.exists():
        who = f.read_text(encoding="utf-8")
        f.unlink()
        return who
    if team.on():
        return None  # with several AIs it has to be known who asks
    for f in (closed.P / ".organum" / "passed").glob(f"{closed.TOOLS}{tool} *"):
        f.unlink()
        return ""
    return None


def number(name, text):
    f = closed.P / ".organum" / "numbers"
    if not f.exists():
        f.parent.mkdir(exist_ok=True)
        f.write_text(secrets.token_hex(16), encoding="utf-8")
    return f"{int(hashlib.sha256((f.read_text(encoding='utf-8') + name + text).encode()).hexdigest(), 16) % 1_000_000:06d}"


def text_of(name):
    from . import challenges as chal
    from .cli import to_certify
    from .project import Project

    p = Project(closed.P)
    index, ch, ids, helped = to_certify(p, name)
    return chal.question(p, index, ch, helped, page=True), (p, index, ch, ids, helped)


def wanted():
    """What waits for the person: first what the task means and how the work has to be done, then the questions of the list."""
    done = closed.certified()
    first = [
        m[1]
        for f in sorted((closed.P / closed.NAME).glob("*.lean"))
        if f.stem not in ("Task", "Workflow", "Team")
        for m in re.finditer(
            r"(?ms)^def (\w+)\b(.*?)(?=^(?:def|theorem|/--|end)\b|\Z)",
            re.sub(r"(?s)/-(?!-).*?-/|--[^\n]*", " ", f.read_text(encoding="utf-8")),
        )
        if re.search(r"\bFormalizes\b", m[2])
    ]
    ours = [n for n in first[-1:] if n not in done]  # the last one written, if there are several
    rules = closed.rules_name()
    if (first or closed.listed()) and rules not in done:
        ours.append(rules)
    left = closed.left_to_ai()  # the AI certifies those
    return ours + [n for n in closed.waiting() if n not in ours and not left(n)]


def pages():
    """Writes a page for each challenge that waits. Gives the names, and what went wrong with others."""
    folder, made, bad = closed.P / PAGES, [], []
    shutil.rmtree(folder, ignore_errors=True)
    for n in wanted():
        try:
            text, _ = text_of(n)
        except Exception as e:
            bad.append(f"{n}: {e}")
            continue
        folder.mkdir(exist_ok=True)
        (folder / f"{n}.md").write_text(
            f"# {n}\n\nNothing is certified yet. Read this to the end. It was written by the software, not by Claude.\n\n````lean\n{text.strip()}\n````\n\n"
            f"**Does the Lean ask for exactly what the words say?** If so, write this in the session:\n\n```\nyes {n} {number(n, text)}\n```\n\n"
            + (
                "Only you can certify this one."
                if closed.first_kind(text)
                or n in ("HowIWorked", team.CHALLENGE)
                or "Formalizes" in text
                else f"Or leave it to Claude, which then certifies it itself, and the answer says so:\n\n```\nleave {n}\n```"
            )
            + "\n\nIf something is wrong with it, write in the session what it is.\n",
            encoding="utf-8",
            newline="\n",
        )
        made.append(n)
    return made, bad


def git(*a):
    return subprocess.run(
        ["git", "-c", "user.name=organum", "-c", "user.email=noreply@organum.invalid", *a],
        cwd=closed.P,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=300,
    )


def keep():
    """Commit and push all of the project, except very large files. Gives what went wrong, or None."""
    info = Path(git("rev-parse", "--absolute-git-dir").stdout.strip()) / "info" / "exclude"
    big = [
        f"/{f.relative_to(closed.P).as_posix()}"
        for f in (closed.P / "data").rglob("*")
        if f.is_file() and f.stat().st_size > BIG
    ]
    info.parent.mkdir(exist_ok=True)
    info.write_text("\n".join(["/files/", *big]) + "\n", encoding="utf-8")
    git("add", "-A")
    if git("diff", "--cached", "--quiet").returncode:
        git("commit", "-q", "-m", "What was done so far, saved by organum")
    if not git("remote").stdout.strip():
        return "there is no GitHub repository to save to"
    r = git("push", "-q", "origin", "HEAD")
    return None if r.returncode == 0 else r.stderr.strip()[-300:]


def link(path):
    owner, repo = (
        git("remote", "get-url", "origin")
        .stdout.strip()
        .removesuffix(".git")
        .rstrip("/")
        .split("/")[-2:]
    )
    return f"https://github.com/{owner.rsplit(':', 1)[-1]}/{repo}/blob/{urllib.parse.quote(git('rev-parse', '--abbrev-ref', 'HEAD').stdout.strip())}/{path}"


def typed(prompt):
    """What the software does with the person's message: None if it is an ordinary one."""
    from . import challenges as chal

    lines = [l for l in prompt.splitlines() if l.strip()]
    if not lines or not re.match(r"\s*(yes\s+\w+\s+\d|leave\s+\w)", lines[0], re.I):
        return None
    found = [SAID.fullmatch(l) for l in lines]
    if not all(found):
        return [
            "✗ Nothing was entered. A message with `yes NAME NUMBER` or `leave NAME` holds nothing else; each stands on a line of its own"
        ]
    out, names = [], {n.lower(): n for n in wanted()}
    for m in found:
        if m[4]:
            words = m[5].replace(",", " ").split()
            out.append(closed.leave(" ".join(names.get(w.lower(), w) for w in words)))
            continue
        n = names.get(m[2].lower())
        if not n:
            out.append(
                f"✗ {m[2]} doesn't wait for you. Waiting: {', '.join(names.values()) or 'none'}"
            )
            continue
        try:
            text, (p, index, ch, ids, helped) = text_of(n)
            if m[3] != number(n, text):
                out.append(
                    f"✗ {n}: that isn't the number at the end of its page, or it changed since. Nothing is certified"
                )
                continue
            c, _ = chal.keep(
                p,
                index,
                ch,
                ids,
                helped=helped,
                through="a Claude Code session in the cloud, with the number from its page",
            )
            out.append(f"✓ {n}: {chal.certifier(c)}")
        except Exception as e:
            out.append(f"✗ {n}: {e}")
    closed.certified()
    return out


def hook(event):
    kind = event.get("hook_event_name")
    if kind == "PreToolUse":
        folder = Path(os.environ["CLAUDE_PROJECT_DIR"]) / ".organum" / "passed"
        closed.at(folder.parent.parent)
        r = closed.hook(event)
        if r["hookSpecificOutput"]["permissionDecision"] == "allow":
            if event["tool_name"] == "Agent" and (no := team.start(event)):
                r["hookSpecificOutput"] |= {
                    "permissionDecision": "deny",
                    "permissionDecisionReason": no,
                }
                return r
            folder.mkdir(parents=True, exist_ok=True)
            (
                folder / f"{event['tool_name']} {event.get('tool_use_id') or secrets.token_hex(4)}"
            ).write_text(event.get("agent_id") or "", encoding="utf-8")
        return r
    from .claude_code import project

    if not (p := project(event["cwd"])):
        return closed.hook(event)
    closed.at(p.root)
    say = lambda t: {"hookSpecificOutput": {"hookEventName": kind, "additionalContext": t}}
    if kind == "UserPromptSubmit":
        try:
            if (done := typed(event.get("prompt", ""))) is None:
                if not team.persons(event.get("prompt", "")):
                    return {}
                f = (
                    closed.P / "trace" / "said.md"
                )  # for a checker, which gets the person's words from here and not from the lead
                f.parent.mkdir(exist_ok=True)
                with f.open("a", encoding="utf-8", newline="\n") as o:
                    o.write(team.persons(event["prompt"]) + "\n\n")
                return {}
            left = wanted()
        except Down as e:
            return say(
                f"The software read this message before you, and could enter nothing: {e}. Tell the person exactly this, and stop."
            )
        return say(
            "The software read this message before you, and did this:\n"
            + "\n".join(done)
            + (
                f"\nStill waiting for the person: {', '.join(left)}."
                if left
                else "\nNothing waits for the person any more, so go on."
            )
            + " Tell the person in one line what was entered and what wasn't. If something still waits, stop after that; if not, go on with the work."
        )
    if kind == "SubagentStop":
        if team.on():
            team.stopped(event)
        return {}
    if kind == "Stop":
        same, said = closed.logs(event["transcript_path"])
        seen = closed.P / ".organum" / "asked"
        down = False
        try:
            made, bad = pages()
        except Down as e:
            made, bad, said, same, down = (
                [],
                [],
                str(e),
                False,
                True,
            )  # what is there is still saved
        now = [
            hashlib.sha256((closed.P / PAGES / f"{n}.md").read_bytes()).hexdigest() for n in made
        ]
        trouble = keep()
        told = f"organum-closed: {said}" if same is not True and closed.steps() else ""
        shown = seen.read_text(encoding="utf-8").split() if seen.exists() else []
        if set(now) - set(shown) and not event.get(
            "stop_hook_active"
        ):  # only a page that the person has no link to yet
            seen.parent.mkdir(exist_ok=True)
            seen.write_text("\n".join(shown + now), encoding="utf-8")
            return {
                "decision": "block",
                "reason": "The software wrote a page for each challenge that waits for the person. End with a short message that gives these links just so, says in one plain sentence what each asks, "
                "and says that each page ends with the words to type here (`yes NAME NUMBER`, or `leave NAME`, or `leave all`), and that several such lines can go in one message. If a reminder about untracked files or commits comes too, leave it out: this software saves the files.\n"
                + "\n".join(f"- [{n}]({link(f'{PAGES}/{n}.md')})" for n in made)
                + ("\nNo page could be made for: " + "; ".join(bad) if bad else "")
                + (
                    f"\nSaving to GitHub failed, so the links don't work yet. Say so: {trouble}"
                    if trouble
                    else ""
                ),
            }
        if bad and not event.get("stop_hook_active"):
            return {
                "decision": "block",
                "reason": "No page could be made for some of what waits for the person, so they can't certify it. Repair it if you can, and otherwise tell them exactly this: "
                + "; ".join(bad),
            }
        if (
            team.on()
            and not made
            and not down
            and (w := closed.waiting())
            and not event.get("stop_hook_active")
        ):
            return {
                "decision": "block",
                "reason": f"These questions wait for a checker, and the person doesn't read them: {', '.join(w)}. Start one with the tool Agent, subagent_type \"checker\", prompt CHECK, and go on. If its objections can't be met, say so with `cannot`, hand in the list without that question, and go on",
            }
        if trouble or told:
            return {
                "systemMessage": told + (f" Saving to GitHub failed: {trouble}" if trouble else "")
            }
        return {}
    return closed.hook(event)
