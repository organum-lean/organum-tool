#!/usr/bin/env python3
"""Tests the installed tool on a small project in a temporary folder: pip install . && python3 test.py
Needs Lean and network access (it fetches Organum). Set ORGANUM_GIT to test against a local copy."""
import json, re, subprocess, sys, tempfile
from pathlib import Path

fails = 0
sys.stdout.reconfigure(encoding="utf-8")


def tool(*args, cwd):
    out = subprocess.run([sys.executable, "-c", "from organum.cli import main; main()", *args], cwd=cwd, capture_output=True, text=True, encoding="utf-8")
    return out.returncode, out.stdout + out.stderr


def expect(label, got, code, *texts):
    global fails
    ok = got[0] == code and all(t in got[1] for t in texts)
    print(("ok   " if ok else "FAIL ") + label + ("" if ok else f": exit {got[0]}\n{got[1]}"))
    fails += not ok


def edit(f, a, b):
    t = f.read_text(encoding="utf-8")
    assert a in t, (f, a)
    f.write_text(t.replace(a, b, 1), encoding="utf-8", newline="\n")


with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    expect("new", tool("new", "Ponds", "--submitter", "tester", cwd=d), 0, "Started")
    P = Path(d) / "Ponds"
    data, claims, code, toml = P / "data/counts.csv", P / "Ponds/Claims.lean", P / "analysis.py", P / "organum.toml"
    expect("push before a check is refused", tool("push", cwd=P), 1, "nothing has been checked yet")
    expect("the example checks", tool("check", cwd=P), 0, "mean_frogs: counts", "1 recorded and 200 made-up")

    # software that does not follow its definition
    original = code.read_text(encoding="utf-8")
    for label, body, why in [("software that rounds", "round(sum(xs) / len(xs), 1) if xs else 0.0", "Lean says"),
                             ("software that fails on an empty list", "sum(xs) / len(xs)", "ZeroDivisionError"),
                             ("software that gives NaN", "float('nan')", "Python gives nan"),
                             ("software off by one only on long lists", "sum(xs) / len(xs) + (len(xs) > 9) if xs else 0.0", "Lean says")]:
        edit(code, "sum(xs) / len(xs) if xs else 0.0", body)
        expect(label, tool("check", cwd=P), 1, "✗ software", why)
        code.write_text(original, encoding="utf-8", newline="\n")
    edit(code, 'follows("mean"', 'follows("meen"')
    expect("a link to no definition", tool("check", cwd=P), 1, "no Lean definition meen")
    code.write_text(original + "\n\ndef helper():\n    pass\n", encoding="utf-8", newline="\n")
    expect("unlinked functions are named", tool("check", cwd=P), 0, "not linked to a Lean definition: analysis.py: helper")
    code.write_text(original, encoding="utf-8", newline="\n")

    # proofs
    edit(claims, "= 5 :=", "= 6 :=")
    expect("a false claim", tool("check", cwd=P), 1, "Lean does not accept")
    edit(claims, "= 6 :=", "= 5 :=")
    edit(claims, "by decide +kernel", "by native_decide")
    expect("a claim with an extra axiom", tool("check", cwd=P), 1, "three axioms alone")
    edit(claims, "by native_decide", "by decide +kernel")

    text = claims.read_text(encoding="utf-8")
    claims.write_text(text + "\n/-- a claim outside. -/\ntheorem outside : 1 = 1 := rfl\n", encoding="utf-8", newline="\n")
    expect("a claim outside Organum's names", tool("check", cwd=P), 1, "namespace Organum.Ponds", "outside")
    claims.write_text(text, encoding="utf-8", newline="\n")

    # data
    edit(data, "north,4,0", "north,5,0")
    expect("data changed after it was recorded", tool("check", cwd=P), 1, "changed since it was recorded")
    edit(data, "north,5,0", "north,4,0")
    expect("push needs the last check to have passed", tool("push", cwd=P), 1, "did not pass")
    expect("retract", tool("retract", "counts", "--reason", "one visit was miscounted", cwd=P), 0, "Organum.Ponds.mean_frogs rests on it")
    expect("a claim on a retracted record is marked", tool("check", cwd=P), 0, "which was retracted")
    edit(data, "north,4,0", "north,5,0"); edit(data, "south,6,1.2", "south,5,1.2")
    expect("record the corrected file", tool("record", cwd=P), 0, "wrote Ponds/Data/Counts.lean")
    got = tool("check", cwd=P)
    expect("the corrected record is not marked", (got[0] + ("retracted" in got[1]), got[1]), 0)

    # another file, with an odd header, an empty cell, a name that looks like a number and a quote
    (P / "data/meter.csv").write_text('id,end,flow (L/s)\n007,true,-1.5\n"a ""b""",false,\n', encoding="utf-8", newline="\n")
    expect("a file with no origin is refused", tool("record", "data/meter.csv", cwd=P), 1, "what it came from")
    expect("record a second file", tool("record", "data/meter.csv", "--about", "Flow readings", "--from", "instrument", "--detail", "meter 2", cwd=P), 0)
    lean = (P / "Ponds/Data/Meter.lean").read_text(encoding="utf-8")
    expect("its types", (0, lean), 0, "id       : String", "c_end    : Bool", "flow_L_s : Option Rat", '⟨"007", true, some (-1.5)⟩', '⟨"a \\"b\\"", false, none⟩')

    # push
    edit(claims, "/-- five frogs", "/-- about five frogs")
    expect("push of files changed since the check", tool("push", cwd=P), 1, "files changed since the last check")
    expect("check again", tool("check", cwd=P), 0)
    got = tool("push", cwd=P)
    expect("push passes Organum's checks", got, 0, "Organum's checks pass", "nothing from your log", "Nothing was sent")
    logs = lambda: "".join(f.read_text(encoding="utf-8") for f in (P / ".organum/outbox/Organum").glob("PondsLog*.lean"))
    expect("and publishes nothing from the log", (0, logs() + "|"), 0) if not logs() else expect("log leaked", (1, logs()), 0)
    expect("push with one step picked", tool("push", "--show", "1", cwd=P), 0, "checked")
    expect("publishes that step only", (int("miscounted" in logs()), logs()), 0, "Action.check")
    expect("retract a record in use", tool("retract", "meter", "--reason", "wrong meter", cwd=P), 0)
    expect("a push of it tells the reader", tool("push", cwd=P), 0, "retracted meter@", "wrong meter")
    saved = P / ".organum/log.jsonl"
    lines = saved.read_text(encoding="utf-8").splitlines()
    saved.write_text("\n".join(l for l in lines if '"record"' not in l) + "\n", encoding="utf-8")
    expect("a log no user could have made", tool("log", cwd=P), 1, "not one this platform could have made")

print("all passed" if not fails else f"{fails} failed")
sys.exit(bool(fails))
