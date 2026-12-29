"""Tests the page with a stand-in for `organum`, so it needs no Lean: python connectors/claude-code/view/test.py"""
import json, tempfile
from pathlib import Path
import view

LEAN = {"Exact95": "one", "ComparedFairly": "two"}
view.RANGES = {n: view.hashlib.sha256(t.encode()).hexdigest()[:16] for n, t in LEAN.items()}
A, OLD = "https://organum.invalid/", "Organum.T.old"


def project(d, lean=LEAN, wrong=False):
    p = Path(d).resolve()
    for f in (".organum", "data", "retractions", "paper"): (p / f).mkdir(exist_ok=True)
    (p / "paper" / "a b.pdf").write_bytes(b"%PDF")
    (p / "data" / "old.csv").write_text('what,found_in\n<b>x</b>,"p. 3, Table 1"\n', encoding="utf-8")
    (p / "organum.toml").write_text('name = "T"\n[[records]]\nname = "old"\nabout = "<i>A table</i>"\nfile = "data/old.csv"\noriginals = ["paper/a b.pdf", "../../etc/passwd"]\n', encoding="utf-8")
    if wrong: (p / "retractions" / "old.json").write_text(json.dumps({"record": "old@1", "reason": "it <u>broke</u>", "by": "Ann", "when": "2026-12-29T00:00:00Z"}), encoding="utf-8")
    (p / ".organum" / "last.json").write_text(json.dumps({"records": [{"name": OLD}], "claims": [{"name": "Organum.T.a", "doc": "d", "words": []}],
        "words": [{"name": f"Organum.T.{n}", "doc": "rounded, IF every case is alike.", "lean": t} for n, t in lean.items()],
        "challenges": [{"name": "Organum.T.Q", "says": "How often?", "answers": ["Organum.T.a"], "words": [f"Organum.T.{n}" for n in lean]}]}), encoding="utf-8")
    def asked(p, *args, say=""):
        v = {"name": "T.a", "kind": "claim", "holds": not wrong, "state": "retracted" if wrong else "proved", "words": "Rests on a record that was retracted" if wrong else "Proved", "says": "How often?", "lean": "Q (102, 436)",
             "sentence": "<script>x</script>", "lines": [["#", "Records it rests on", False], ["!" if wrong else "▪", "old, retracted" if wrong else "old", wrong]]}
        if "--text" in args: return {"text": say.replace("organum:a", A + "T.a?1"), "links": {A + "T.a?1": v}}
        return [{"name": "T.old", "kind": "record", "says": "a table", "lines": [*v["lines"][1:], ["#", "Also resting on old", False], ["!", "Rests on a record that was retracted: a: Q (102, 436)", True]]}]
    view.asked = asked
    f, _, lost = view.draw(p, "[<script>x</script>](organum:a) [y](javascript:z)\n\nplain (✗ no such statement here: `b`)")
    return f.read_text(encoding="utf-8"), lost


def test(says, ok):
    print("ok  " if ok else "FAIL", says); assert ok


with tempfile.TemporaryDirectory() as d:
    h, lost = project(d)
    body = h.split("<body>")[1].split("<script>\ndocument")[0]
    test("a known range is drawn, with its ends", "10.2% to 43.6%" in h and "left:10.2%;width:33.4%" in h)
    test("what it assumes is shown, with the definition it stands in", "<b>IF</b> every case is alike." in h and "definition Exact95" in h)
    test("nothing from the answer or the data becomes markup", not any(t in body for t in ("<script>", "<u>", "<i>A", "<b>x", 'href="javascript')))
    test("a place opens the page of the original", 'href="../paper/a%20b.pdf#page=3"' in h)
    test("a file outside the project isn't linked", 'passwd"' not in h)
    test("a link that led nowhere is reported", lost == ["(✗ no such statement here: `b`)"])
    test("a statement that holds is green, and nothing is called wrong", 'class="claim good"' in h and 'class="band"' not in h)
    h, _ = project(d, lean={**LEAN, "Exact95": "something else"})
    test("another definition with the same name is not drawn", "10.2%" not in h and "Q (102, 436)" in h)
    h, _ = project(d, wrong=True)
    test("a record marked wrong is red, says why, and names what falls", all(t in h for t in ('class="claim bad"', "Marked as wrong: old", "it &lt;u&gt;broke&lt;/u&gt;", "<li>a: How often?</li>", 'class="bars off"')) and 'class="claim good"' not in h)
