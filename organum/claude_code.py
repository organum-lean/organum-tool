"""The connector to Claude Code, called by the files in connectors/claude-code/. Claude Code sends one event as JSON; the answer is JSON too.

  UserPromptExpansion  the person typed /organum:certify. The challenge is shown to them, and once they type `yes` it is
                       kept. The command is always stopped here, so Claude takes no part in it.
  PreToolUse           Claude wants to certify, or to change a certification: refused.
  SessionStart         remember the project as it is, so that only later changes are checked, and name its plug-ins.
  Stop                 Claude is done: check the project if it changed, and send Claude back to what fails.

This keeps an AI from certifying by mistake or by habit. It is no lock: a program that runs as you can do what you can."""
import contextlib, io, json, os, re, sys, time
from pathlib import Path

LONGEST = 9000      # characters: Claude Code may cut a longer message, and a person must see all they certify
LATE = 3600         # seconds after which a challenge is shown again before it is certified

BEFORE = r"(?:^|[\s;&|(/\\\"'`])"
PERSON = re.compile(BEFORE + r"organum(?:\.exe|\.cli)?[\"']?\s+(?:certify|compare)\b(?P<rest>[^;&|\n]*)")
HOOKS = re.compile(BEFORE + r"organum-claude\b|/organum:certify\b|\borganum[./\\]claude_code\b")


def project(cwd):
    """The project the person is in, or the only one directly inside this folder. None if there is none."""
    from .project import Project
    here = Path(cwd)
    for d in [here, *here.parents]:
        if (d / "organum.toml").is_file(): return Project(d)
    inside = [f.parent for f in here.glob("*/organum.toml")]
    return Project(inside[0]) if len(inside) == 1 else None


def notes(p): return p.root / ".organum" / "claude-code.json"


def noted(p):
    try: return json.loads(notes(p).read_text(encoding="utf-8"))
    except (FileNotFoundError, json.JSONDecodeError): return {}


def note(p, **new):
    from .project import write
    write(notes(p), json.dumps({**noted(p), **new}, ensure_ascii=False) + "\n")


def certify(event):
    """What the person reads. The first command shows the challenge; the same one with `yes` keeps it, if it is still what was shown."""
    from . import challenges as chal
    from .cli import to_certify
    from .project import Problem
    words = event.get("command_args", "").split()
    if not words or len(words) > 2 or (len(words) == 2 and words[1].lower() != "yes"):
        raise Problem("say which challenge: /organum:certify NAME")
    p = project(event["cwd"])
    if not p: raise Problem("no organum.toml here. Open the project's folder in Claude Code")
    if not p.submitter: raise Problem("organum.toml: say who you are, with `submitter`")
    index, ch, ids, helped = to_certify(p, words[0])
    text = chal.question(p, index, ch, helped)
    name = chal.brief(ch["name"]).removeprefix(p.name + ".")
    if len(text) > LONGEST: raise Problem(f"{name} is too long to show here in full. Certify it in a terminal of your own: organum certify {name}")
    before = noted(p).get("shown", {})
    same = before.get("session") == event.get("session_id") and before.get("text") == text and time.time() - before.get("when", 0) < LATE
    if len(words) == 2 and same:
        c, f = chal.keep(p, index, ch, ids, helped=helped, through="Claude Code")
        note(p, shown={})
        return f"✓ {name}: {chal.certifier(c)}\n  kept in {f.relative_to(p.root).as_posix()}; commit it with the challenge"
    note(p, shown={"session": event.get("session_id"), "text": text, "when": time.time()})
    first = "This is not what you were last shown here, so nothing was certified. Read it as it is now.\n" if len(words) == 2 else ""
    return (f"{first}{text}\nDoes the Lean ask for exactly what the words say? If so, type:\n  /organum:certify {name} yes\n"
            "If not, tell Claude what is wrong with it. Nothing is certified yet.")


def refused(event):
    """Why Claude may not do this, or whether to ask the person first; None if it is no matter of ours."""
    given = event.get("tool_input", {})
    changed = str(given.get("file_path") or given.get("notebook_path") or "").replace("\\", "/")
    if m := re.search(r"^(.*)/challenges/[^/]+\.json$", changed):
        if (Path(m[1]) / "organum.toml").is_file(): return "deny", "Only a person certifies a challenge, so don't write in challenges/. Ask them to type /organum:certify NAME"
    command = str(given.get("command", ""))
    if HOOKS.search(command): return "deny", "Only the person types this, in Claude Code itself. Ask them to type /organum:certify NAME"
    asked = [m["rest"] for m in PERSON.finditer(command)]
    if any("--ai" not in rest for rest in asked):
        return "deny", ("This says that a person read it. Ask them to type /organum:certify NAME, or for `organum compare` to run it in a terminal of their own. "
                        "Do it as an AI, with --ai and your name, only if they ask for that")
    if asked: return "ask", "Claude would certify or compare this as an AI. Readers will see that no person did."


def checked(event):
    """Check a project that changed. What to tell Claude if it fails, or the person if it holds."""
    from . import cli
    from .platform import files_hash
    from .project import Problem
    p = project(event["cwd"])
    if not p: return {}
    now = files_hash(p)
    if now == noted(p).get("files"): return {}
    said, here = io.StringIO(), os.getcwd()
    os.chdir(p.root)
    try:
        with contextlib.redirect_stdout(said):
            try: failed = cli.check(type("Args", (), {"claims": False}))
            except Problem as e: failed = True; print(f"✗ {e}")
    finally: os.chdir(here)
    note(p, files=files_hash(p))
    text = said.getvalue().strip()
    if not failed: return {"systemMessage": "organum check passed:\n" + "\n".join(l for l in text.splitlines() if l.startswith("✓"))}
    return {"decision": "block", "reason": "The project changed, and `organum check` fails:\n" + text[-6000:] +
            "\n\nFix it. If it can't be fixed now, or the person left it unfinished on purpose, say so plainly and stop. Never weaken a challenge to make it pass."}


def answer(event):
    from .project import Problem, find_lean
    kind = event.get("hook_event_name")
    if kind == "PreToolUse":
        r = refused(event)
        return {"hookSpecificOutput": {"hookEventName": kind, "permissionDecision": r[0], "permissionDecisionReason": r[1]}} if r else {}
    find_lean()
    if kind == "UserPromptExpansion":
        if event.get("command_name") != "organum:certify": return {}
        try: text = certify(event)
        except Problem as e: text = f"✗ {e}"
        return {"decision": "block", "reason": text, "hookSpecificOutput": {"hookEventName": kind, "suppressOriginalPrompt": True}}
    try:
        if kind == "SessionStart":
            from .platform import files_hash
            if p := project(event["cwd"]):
                note(p, files=files_hash(p))
                added = [f"organum {c}" for c in p.commands] + [f"it can record .{k} files" for k in p.readers]
                return {"hookSpecificOutput": {"hookEventName": kind, "additionalContext":
                        f"{p.root} is the Organum project {p.name}." + (f" Its plug-ins add: {'; '.join(added)}." if added else "")}}
        if kind == "Stop": return checked(event)
    except Problem as e: return {"systemMessage": f"organum: {e}"}
    return {}


def main():
    sys.stdin.reconfigure(encoding="utf-8")
    sys.stdout.reconfigure(encoding="utf-8")
    print(json.dumps(answer(json.load(sys.stdin))))
