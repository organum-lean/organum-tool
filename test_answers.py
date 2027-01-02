"""Tests what an answer is drawn from, and the page, with a made-up check, so it needs no Lean: python test_answers.py"""

import contextlib
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from organum import answers, drawing, show

os.environ["ORGANUM_VIEW"] = "closed"  # no browser
LEAN = {"Exact95": "one", "ComparedFairly": "two"}
answers.RANGES = {n: hashlib.sha256(t.encode()).hexdigest()[:16] for n, t in LEAN.items()}
TO, OLD, A = "https://organum.invalid/T.a?1", "Organum.T.old", "Organum.T.a"
TEXT = "[<script>x</script>](organum:a) [y](javascript:z)\n\nplain (✗ no such statement here: `b`)"


class Made:
    """A project with one table, its original, and one answer. Only its files are real."""

    name, last_check = "T", Path("none")
    records = [
        {
            "name": "old",
            "about": "<i>A table</i>",
            "file": "data/old.csv",
            "originals": ["paper/a b.pdf", "../../etc/passwd"],
        }
    ]

    def __init__(self, root, lean=LEAN, wrong=False):
        self.root = root
        for f in ("data", "retractions", "paper"):
            (root / f).mkdir(exist_ok=True)
        (root / "paper" / "a b.pdf").write_bytes(b"%PDF")
        table = 'what,found_in\n<b>x</b>,"p. 3, Table 1"\n'
        (root / "data" / "old.csv").write_text(table, encoding="utf-8")
        if wrong:
            note = {
                "record": "old@1",
                "reason": "it <u>broke</u>",
                "by": "Ann",
                "when": "2026-12-29T",
            }
            (root / "retractions" / "old.json").write_text(json.dumps(note), encoding="utf-8")
        doc = "rounded, IF every case is alike."
        words = [{"name": f"Organum.T.{n}", "doc": doc, "lean": t} for n, t in lean.items()]
        last = {"records": [{"name": OLD, "id": "old@1"}], "words": words}
        rests = {"name": OLD, "says": "old", "wrong": wrong, "compared": ["Not compared", True]}
        view = {
            "name": "T.a",
            "kind": "claim",
            "holds": not wrong,
            "state": "retracted" if wrong else "proved",
            "words": "Rests on a record that was retracted" if wrong else "Proved",
            "says": "How often?",
            "lean": "Q (102, 436)",
            "lines": [["#", "Records it rests on", False], ["▪", "old", wrong]],
            "full": A,
            "question": "Organum.T.Q",
            "certified": [["Certified by a person: Ann", False]],
            "typed": [],
            "uses": [f"Organum.T.{n}" for n in lean],
            "rests": [rests],
            "falls": ["a: How often?"] if wrong else [],
        }
        self.current, self.checks = True, 0
        show.facts = lambda p: (last, {}, self.current)
        show.views = lambda p, names: [
            {**view, "name": "T.old", "full": OLD, "kind": "record", "says": "a table"}
        ]
        show.linked = lambda p, text: {
            "text": text.replace("organum:a", TO) if self.current else "x (✗ not there: `a`)",
            "links": {TO: {**view, "sentence": "<script>x</script>"}} if self.current else {},
        }

        def check(p):
            self.current, self.checks = True, self.checks + 1

        answers.check_again = check


def test(says, ok):
    print("ok  " if ok else "FAIL", says)
    if not ok:
        sys.exit(1)


def serve(folder, *asked):
    run = [sys.executable, "-m", "organum.connect_mcp", "--answers", str(folder)]
    lines = "".join(json.dumps({"jsonrpc": "2.0", **a}) + "\n" for a in asked)
    out = subprocess.run(run, input=lines, capture_output=True, encoding="utf-8", timeout=60)
    return [json.loads(l) for l in out.stdout.splitlines()]


with tempfile.TemporaryDirectory() as d, contextlib.chdir(Path(__file__).resolve().parent):
    root = Path(d).resolve()
    page = root / ".organum" / "answer.html"
    page.parent.mkdir()
    p = Made(root)
    told = drawing.shown(p, TEXT)
    h = page.read_text(encoding="utf-8")
    body = h.split("<body>")[1].split("<script>\ndocument")[0]
    test(
        "a known range is drawn, with its ends",
        "10.2% to 43.6%" in h and "left:10.2%;width:33.4%" in h,
    )
    test(
        "what it assumes is shown, with the definition it stands in",
        "<b>IF</b> every case is alike." in h and "definition Exact95" in h,
    )
    test(
        "nothing from the answer or the data becomes markup",
        not any(t in body for t in ("<script>", "<u>", "<i>A", "<b>x", 'href="javascript')),
    )
    test("a place opens the page of the original", 'href="../paper/a%20b.pdf#page=3"' in h)
    test("a file outside the project isn't linked", 'passwd"' not in h)
    test("a link that led nowhere is reported", "no link: (✗ no such statement here: `b`)" in told)
    test(
        "a statement that holds is green, and nothing is called wrong",
        'class="claim good"' in h and 'class="band"' not in h,
    )
    test("the last answer is drawn again without its text", drawing.shown(p) == told)
    found = answers.pane(p, TEXT)["links"][TO]
    test(
        "a pane gets the same in words, without the data",
        found["ranges"] == ["10.2% to 43.6%"] and "rows" not in found["records"][0],
    )

    p = Made(root, lean={**LEAN, "Exact95": "something else"})
    drawing.shown(p, TEXT)
    h = page.read_text(encoding="utf-8")
    test(
        "another definition with the same name is not drawn",
        "10.2%" not in h and "Q (102, 436)" in h,
    )

    p = Made(root)
    p.current = False
    stale = answers.of(p, TEXT, check=False)
    test("without a check, an old one is called old", stale["stale"] and not p.checks)
    fresh = answers.of(p, TEXT)
    test(
        "an answer that is newer than the last check is found, after one check",
        p.checks == 1 and len(fresh["links"]) == 1 and not fresh["stale"],
    )

    p = Made(root, wrong=True)
    drawing.shown(p, TEXT)
    h = page.read_text(encoding="utf-8")
    red = (
        'class="claim bad"',
        "Marked as wrong: old",
        "it &lt;u&gt;broke&lt;/u&gt;",
        "<li>a: How often?</li>",
        'class="bars off"',
    )
    test(
        "a record marked wrong is red, says why, and names what falls",
        all(t in h for t in red) and 'class="claim good"' not in h,
    )

    hello = {"id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}
    call = {"id": 3, "method": "tools/call", "params": {"name": "show_answer"}}
    got = serve(root, hello, {"method": "notifications/x"}, {"id": 2, "method": "tools/list"}, call)
    test(
        "the server for answers has one tool, and says when there is no project",
        [t["name"] for t in got[1]["result"]["tools"]] == ["show_answer"]
        and got[2]["result"]["isError"]
        and "is not the folder of a project" in got[2]["result"]["content"][0]["text"],
    )
