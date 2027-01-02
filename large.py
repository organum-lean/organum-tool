"""Tests the installed tool on large made-up projects: pip install '.[closed]' && python large.py

test.py tries every command on small projects. This one makes projects as large as real work
becomes, and holds each step to a limit of time, of memory and of the length of its reply.
Each part stands for a fault that only a large project showed, and everything in it is made up.
`python large.py --steps 500` is a quick try. Needs Lean."""

import argparse
import json
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from organum.project import find_lean, takes

ANN = "1" * 32
SOURCE = f"{'a' * 16}.csv"
REPLY = 20_000  # characters: what an AI can still read well in one reply
fails = 0


def measured(command, said="", cwd=None):
    """What a command prints, its seconds, and the most memory (MB) that it and what it starts held."""
    start, most = time.monotonic(), 0
    it = subprocess.Popen(
        [sys.executable, "-c", *command],
        cwd=cwd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
    )
    out = []
    reader = threading.Thread(target=lambda: out.append(it.communicate(said)[0]))
    reader.start()
    while reader.is_alive():
        most = max(most, takes(it.pid))
        reader.join(1)
    return out[0], time.monotonic() - start, most


def expect(label, got, *texts, seconds, memory=6000, reply=REPLY, never=()):
    """One step: its reply holds these texts, and it stayed within its limits."""
    global fails
    said, took, most = got
    wrong = [f"it doesn't say {t!r}" for t in texts if t not in said]
    wrong += [f"it says {t!r}" for t in never if t in said]
    wrong += [f"it took more than {seconds} s"] * (took > seconds)
    wrong += [f"it took more than {memory} MB"] * (most > memory)
    wrong += [f"its reply is longer than {reply} characters"] * (len(said) > reply)
    numbers = f"{took:.0f} s, {most} MB, {len(said)} characters"
    print(("FAIL " if wrong else "ok   ") + f"{label}: {numbers}", flush=True)
    if wrong:
        print("     " + "; ".join(wrong) + "\n" + said[-1500:], flush=True)
    fails += bool(wrong)


def tool(project, *args):
    return measured(["from organum.cli import main; main()", *args], cwd=project)


def doors(project, *asks):
    """What a closed project replies to these requests of an AI."""
    lines = [
        {"id": i, "method": "tools/call", "params": {"name": name, "arguments": given}}
        for i, (name, given) in enumerate(asks)
    ]
    start = "from organum.connect_mcp import main; main()"
    said, took, most = measured(
        [start, "--closed", str(project)], "".join(json.dumps(x) + "\n" for x in lines)
    )
    replies = [json.loads(x) for x in said.splitlines() if x.startswith("{")]
    return "\n".join(r["result"]["content"][0]["text"] for r in replies) or said, took, most


def certify(project, *names):
    """A person reads each of these in Claude Code and says yes."""
    for args in [f"{n}{step}" for n in names for step in ("", " next", " yes")]:
        event = {
            "hook_event_name": "UserPromptExpansion",
            "session_id": "c",
            "cwd": str(project),
            "command_name": "organum:certify",
            "command_args": args,
        }
        start = "from organum.claude_code import main; main()"
        said = measured([start, "--connector", "1"], json.dumps(event))
        if args.endswith(" yes"):
            expect(args.removesuffix(" yes") + " is certified", said, "certified by", seconds=120)


def started(folder, name):
    tool(folder, "new", name, "--submitter", ANN, "--called", "tester")
    project = Path(folder) / name
    tool(project, "withdraw", "--example")
    return project


def draft(module, body, *imports):
    lines = "".join(f"import {i}\n" for i in ("Organum.Core", *imports))
    text = f"{lines}\n/-! Made up. -/\n\nnamespace Organum.Long\n\n{body}\nend Organum.Long\n"
    return "draft", {"module": module, "text": text}


def answer(name, value, module):
    proof = f"theorem answer : {name} {value} := by unfold {name}; decide +kernel"
    text = f"import Long.{module}\nopen Organum.Long\n\n{proof}\n"
    return "answer", {"challenge": name.rsplit(".", 1)[-1], "text": text}


GROW = """
import sys
from organum import closed
closed.at(sys.argv[1])
steps = int(sys.argv[2])
for i in range(steps // 2):  # every question opens tables: one rule keeps all of these in mind
    closed.note("opens", f"table {i}", b"", "person", "Total")
for i in range(steps - steps // 2):
    closed.CALL = f"read: made up {i}"
    closed.note("read", f"made up {i}", b"x")
print(len(closed.steps()), "steps")
"""


def long_work(folder, steps):
    """One AI works for very long: a log of thousands of steps, many drafts that failed, and
    questions whose names stand in namespaces of their own."""
    project = started(folder, "Long")
    source = project / "data/originals" / SOURCE
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text("pond,frogs\nnorth,41\nsouth,42\n", encoding="utf-8", newline="\n")
    columns = {"columns": ["pond", "frogs"], "as_names": ["pond", "frogs"]}
    table = {"file": SOURCE, "name": "visits", "about": "one visit", **columns}
    total = "answer = (visits.value.map (·.frogs)).sum"
    question = "/-- {0} -/\ndef {1} (answer : Nat) : Prop := {2}\n"
    asks = question.format("the frogs heard in all.", "Total", total)
    asks += question.format("the same, in a part.", "Part.Inside", total)
    asks += question.format("the number of visits.", "Other.Count", "answer = visits.value.length")
    first = [("record", table), draft("Asks", asks, "Long.Data.Visits", "Long.Workflow")]
    expect("the questions", doors(project, *first), "Lean accepts the text", seconds=300)
    certify(project, "HowIWorked", "Total", "Part.Inside", "Other.Count")

    found = [answer("Total", 83, "Asks"), answer("Part.Inside", 83, "Asks")]
    expect(
        "answers to questions inside and outside a namespace",
        doors(project, *found),
        "✓ accepted: Total 83",
        "✓ accepted: Part.Inside 83",
        never=["no person has certified"],
        seconds=300,
    )

    bad = "/-- wrong. -/\ntheorem wrong{0} : 1 = 2 := by decide\n"
    failed = [draft(f"Bad{i}", bad.format(i)) for i in range(20)]
    expect("20 drafts that Lean refuses", doors(project, *failed), seconds=300, reply=60_000)
    left = [f.name for f in (project / "Long").glob("Bad*.lean")]
    expect("none of them stays", (f"{left}", 0, 0), "[]", seconds=1)
    expect(
        "an answer after them",
        doors(project, answer("Other.Count", 2, "Asks")),
        "✓ accepted",
        seconds=120,
    )

    grown = measured([GROW, str(project), str(steps)])
    expect(f"a log with {steps} more steps", grown, " steps", seconds=600)
    expect("one more request", doors(project, ("read", {"file": "organum.toml"})), seconds=60)
    done = doors(project, ("finish", {}))
    expect("Lean checks all of it", done, "HowIWorked holds", seconds=1200, memory=9000)
    expect("and the whole project", tool(project, "check"), "claims hold", seconds=600)


CHECK = """
import sys
from pathlib import Path
from organum import closed, team
closed.at(Path(sys.argv[1]))
print(team.check())
"""


def reports(folder, steps):
    """A checker asks for the person's words. Claude Code keeps the reports of other AIs in the same
    place, and there are many."""
    project = started(folder, "Team")
    measured(["from organum.connect_mcp import main; main()", "--closed", str(project), "team"])
    one = '<agent-message from="made{0}">\nPAPER Made{0}: {1}\n</agent-message>\n\n'
    words = "".join(one.format(i, "This is made up. " * 400) for i in range(steps // 100))
    said = project / "trace/said.md"
    said.parent.mkdir(exist_ok=True)
    said.write_text("Go on.\n\n" + words, encoding="utf-8", newline="\n")
    label = f"the person's words among {len(words):,} characters of reports"
    checked = measured([CHECK, str(project)])
    expect(label, checked, "Go on.", never=["PAPER Made", "Traceback"], seconds=60)


def many_entries(folder, count):
    """A project with many records, definitions and results."""
    project = started(folder, "Wide")
    for i in range(5):
        rows = "".join(f"p{i}n{n},{(n * 7 + i) % 50}\n" for n in range(1000))
        source = Path(folder) / f"table{i}.csv"
        source.write_text("pond,frogs\n" + rows, encoding="utf-8", newline="\n")
        about = ["--about", "one visit", "--from", "person", "--unseen"]
        entered = tool(project, "record", str(source), *about)
        expect(f"table {i + 1} of 1,000 rows", entered, "is a record", seconds=180)
    one = (
        "/-- number {0}. -/\ndef part{0} : Nat := ((table{1}.value.take {0}).map (·.frogs)).sum\n\n"
        "/-- it isn't more than all. -/\n"
        "theorem small{0} : part{0} ≤ (table{1}.value.map (·.frogs)).sum := by decide +kernel\n\n"
    )
    body = "".join(one.format(i, i % 5) for i in range(count))
    imports = "".join(f"import Wide.Data.Table{i}\n" for i in range(5))
    text = f"{imports}\n/-! Made up. -/\n\nnamespace Organum.Wide\n\n{body}end Organum.Wide\n"
    (project / "Wide/Claims.lean").write_text(text, encoding="utf-8", newline="\n")
    expect("the check", tool(project, "check"), f"{count} claims hold", seconds=900)
    expect("the check again", tool(project, "check"), f"{count} claims hold", seconds=300)
    expect("one verdict", tool(project, "show", "small7", "--verdict"), "proved", seconds=300)


def main():
    given = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    given.add_argument("--steps", type=int, default=6000, help="how long the log is")
    given.add_argument("--entries", type=int, default=300, help="how many results there are")
    a = given.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    find_lean()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as folder:
        reports(folder, a.steps)
        long_work(folder, a.steps)
        many_entries(folder, a.entries)
    print(f"{fails} failed" if fails else "all passed")
    sys.exit(bool(fails))


if __name__ == "__main__":
    main()
