#!/usr/bin/env python3
"""Tests the installed tool on a small project in a temporary folder: pip install . && python3 test.py
Needs Lean and network access (it fetches Organum). Set ORGANUM_GIT to test against a local copy."""
import json, os, re, shutil, subprocess, sys, tempfile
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
    expect("new", tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d), 0, "Started")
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
    expect("record a second file", tool("record", "data/meter.csv", "--about", "Flow readings", "--from", "instrument", "--detail", "meter 2", "--unseen", cwd=P), 0, "meter is a record")
    lean = (P / "Ponds/Data/Meter.lean").read_text(encoding="utf-8")
    expect("its types", (0, lean), 0, "id       : String", "c_end    : Bool", "flow_L_s : Option Rat", '⟨"007", true, some (-1.5)⟩', '⟨"a \\"b\\"", false, none⟩')

    # plugins: a reader, another program that follows a definition, a command
    original = toml.read_text(encoding="utf-8")
    write = lambda f, t: ((P / f).parent.mkdir(exist_ok=True), (P / f).write_text(t, encoding="utf-8", newline="\n"))
    setting = lambda t: toml.write_text(original + t, encoding="utf-8", newline="\n")
    write("data/toads.txt", "pond;toads\nnorth;2\n")
    expect("a kind of file nothing reads", tool("record", "data/toads.txt", "--about", "Toads", "--from", "person", cwd=P), 1, "[read]")
    write("tools/read.py", "import sys\nprint(open(sys.argv[1]).read().replace(';', ','))\n")
    write("tools/mean.py", "import json, sys\nfor l in sys.stdin:\n    [x] = json.loads(l)\n    print(sum(x) / len(x) if x else 0)\n")
    write("tools/count.py", "import json, os\nprint('claims:', len(json.load(open(os.environ['ORGANUM_CHECK']))['claims']))\n")
    plugins = """
[read]
txt = "python tools/read.py"

[commands]
count = "python tools/count.py"

[[follows]]
lean = "mean"
run = "python tools/mean.py"
data = "frogs"
"""
    setting(plugins)
    expect("a reader plugin", tool("record", "data/toads.txt", "--about", "Toads", "--from", "person", "--unseen", cwd=P), 0, "toads is a record")
    lean = (P / "Ponds/Data/Toads.lean").read_text(encoding="utf-8")
    expect("its record names the plugin", (0, lean), 0, '⟨"north", 2⟩', "Read by the plugin `python tools/read.py`")
    expect("a program that follows a definition", tool("check", cwd=P), 0, "it and mean agree on 1 recorded and 200 made-up")
    expect("a command, from a folder inside the project", tool("count", cwd=P / "data"), 0)
    reader = P / "tools/read.py"
    edit(reader, "';', ','))", "';', ',').replace('2', '3'))")
    expect("a reader that changes the data", tool("check", cwd=P), 1, "changed since it was recorded")
    edit(reader, ".replace('2', '3')", "")
    expect("remove a record", tool("remove", "toads", cwd=P), 0, "data/toads.txt is still there")
    expect("remove one in use", tool("remove", "counts", cwd=P), 1, "still used in Ponds/Claims.lean")
    follow = P / "tools/mean.py"
    for label, a, b, why in [("a program that gives a wrong answer", "else 0", "else 1", "Lean says"),
                             ("a program that says it passed", "print(sum(x) / len(x) if x else 0)", "print('true')", "Lean says"),
                             ("a program that leaves inputs out", "print(", "if x: print(", "one answer for each"),
                             ("a program that stops early", "    [x] =", "    sys.exit(0)\n    [x] =", "one answer for each"),
                             ("a program that fails", "import json, sys", "import json, sys, nothing_here", "nothing_here")]:
        edit(follow, a, b)
        expect(label, tool("check", cwd=P), 1, "✗ software", why)
        edit(follow, b, a)
    setting(plugins.replace("count =", "check ="))
    expect("a plugin cannot replace a command", tool("check", cwd=P), 1, "the tool's own command")
    setting(plugins.replace("txt =", "csv ="))
    expect("a plugin cannot replace a format the tool reads", tool("check", cwd=P), 1, "the tool reads .csv itself")
    setting(plugins)
    expect("check with plugins", tool("check", cwd=P), 0)
    edit(follow, "else 0", "else 0.0")
    expect("push after a plugin changed", tool("push", cwd=P), 1, "files changed since the last check")
    toml.write_text(original, encoding="utf-8", newline="\n")
    expect("a mistyped command", tool("chek", cwd=P), 1, "Did you mean `organum check`")

    # push
    expect("check without them", tool("check", cwd=P), 0)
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
    expect("it is checked again first", tool("check", cwd=P), 0, "Retracted:", "wrong meter")
    expect("a push of it tells the reader", tool("push", cwd=P), 0, "retracted meter@", "wrong meter", "what you retracted")
    told = "".join(f.read_text(encoding="utf-8") for f in (P / ".organum/outbox/Organum").glob("PondsRetractions*.lean"))
    expect("in Organum's own form, under the record's name there", (bool(re.search(r': Retraction :=\s+\{ record := "Ponds\.R[0-9a-f]{16}", reason := "wrong meter" \}', told)), told), 1)
    saved = P / ".organum/log.jsonl"
    lines = saved.read_text(encoding="utf-8").splitlines()
    saved.write_text("\n".join(l for l in lines if '"record"' not in l) + "\n", encoding="utf-8")
    expect("a log no user could have made", tool("log", cwd=P), 1, "not one this platform could have made")

    # a paper: claims first, then a test, then its text
    expect("another project", tool("new", "Rain", "--submitter", "github:1", "--called", "Tester", cwd=d), 0, "Started")
    R = Path(d) / "Rain"
    toml, stated = R / "organum.toml", R / "Rain/Stated.lean"
    write = lambda f, t: ((R / f).parent.mkdir(parents=True, exist_ok=True), (R / f).write_text(t, encoding="utf-8", newline="\n"))
    git = lambda *a: subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *a], cwd=R, check=True, capture_output=True)
    git("init", "-q"); git("add", "."); git("commit", "-qm", "start")
    write("Rain/Stated.lean", """import Organum.Core

/-! What the paper claims, before any result. -/

namespace Organum.Rain

/-- one visit to a pond. -/
structure Visit where
  pond : String
  wet : Bool
  frogs : Rat
  note : Option String
  deriving Repr, DecidableEq

/-- frogs heard over some visits. -/
def heard (l : List Visit) : Rat := (l.map (·.frogs)).sum

/-- more frogs are heard on wet days. -/
def WetHelps (l : List Visit) : Prop := heard (l.filter (fun v => !v.wet)) < heard (l.filter (·.wet))
instance (l : List Visit) : Decidable (WetHelps l) := by unfold WetHelps; infer_instance

/-- as many visits on wet days as on dry ones. -/
def Fair (l : List Visit) : Prop := (l.filter (·.wet)).length = (l.filter (fun v => !v.wet)).length
instance (l : List Visit) : Decidable (Fair l) := by unfold Fair; infer_instance

/-- k visits were made. -/
def Visits (l : List Visit) (k : Nat) : Prop := l.length = k

/-- frogs follow the rain. -/
def Follows (l : List Visit) : Prop := WetHelps l ∧ l ≠ []
instance (l : List Visit) : Decidable (Follows l) := by unfold Follows; infer_instance

theorem can_hold : WetHelps [⟨"n", true, 2, none⟩, ⟨"n", false, 1, none⟩] := by decide +kernel

end Organum.Rain
""")
    base = toml.read_text(encoding="utf-8")
    entries = """
[[claims]]
name = "Follows"
role = "main"
test = "both tests below"

[[claims]]
name = "WetHelps"
supports = "Follows"
sample = "Fair"
test = "two visits to each pond, one wet and one dry"

[[claims]]
name = "Visits"
supports = "Follows"
because = "a claim on no visits would be empty"
leaves_out = "how long each visit was"
test = "count the rows"
reports = true

[[claims]]
name = "hope"
role = "future"
words = "Toads would follow the rain too."
"""
    toml.write_text(base + entries, encoding="utf-8", newline="\n")
    expect("the claims, as a tree", tool("claims", cwd=R), 0, "Main claim", "WetHelps: more frogs are heard", "not shown to be able to fail; draft; no answer yet",
           "argued to carry Follows: NO REASON GIVEN", "only reports; draft", "For the future, not supported here", "argued in words, not checked")
    expect("a claim no result could refute", tool("freeze", "WetHelps", "--results", "unseen", cwd=R), 1, "made-up results: one where it fails")
    edit(stated, "\nend Organum.Rain", """
/-- it can fail, and an empty sample is no support. -/
theorem can_fail : ¬ WetHelps [⟨"n", true, 1, none⟩, ⟨"n", false, 1, none⟩] ∧ ¬ WetHelps [] := by decide +kernel

/-- the first test carries the main claim. -/
theorem carries (l : List Visit) (h : WetHelps l) (some_visit : l ≠ []) : Follows l := ⟨h, some_visit⟩

end Organum.Rain""")
    expect("freeze needs to know who saw the results", tool("freeze", "WetHelps", cwd=R), 1, "--results unseen")
    expect("freeze", tool("freeze", "WetHelps", "--results", "unseen", cwd=R), 0, "tester/rain/WetHelps, version 1", "Commit that file")
    expect("freeze a report", tool("freeze", "Visits", "--results", "unseen", cwd=R), 0, "version 1")
    expect("words can't be frozen", tool("freeze", "hope", "--results", "unseen", cwd=R), 1, "argued in words")
    expect("freeze twice", tool("freeze", "WetHelps", "--results", "unseen", cwd=R), 1, "has not changed")
    edit(stated, "theorem can_hold", "/-- it can hold. -/\ntheorem can_hold")
    edit(stated, "/-- k visits were made. -/", "/-- k visits were made in all. -/")
    expect("only the changed claim is reported", tool("claims", cwd=R), 0, "WetHelps: more frogs are heard on wet days.\n      can fail; version 1", "proved to carry Follows, assuming l ≠ [] (Rain.carries)", "CHANGED since version 1")
    expect("a frozen claim that changed", tool("check", cwd=R), 1, "Visits changed since version 1 was frozen")
    expect("a new version needs a reason", tool("freeze", "Visits", "--results", "unseen", cwd=R), 1, "why it changed")
    expect("version 2", tool("freeze", "Visits", "--results", "unseen", "--note", "says what is counted", cwd=R), 0, "version 2")
    git("add", "."); git("commit", "-qm", "frozen")
    kept = R / "claims/WetHelps.v1.json"
    original = kept.read_text(encoding="utf-8")
    kept.write_text(original.replace("unseen", "seen"), encoding="utf-8", newline="\n")
    expect("a frozen version that was edited", tool("claims", cwd=R), 1, "edited after it was frozen")
    kept.write_text(original, encoding="utf-8", newline="\n")

    # the test: original files, a program that makes the table, rows of the shape the claim named
    for i, (pond, wet, frogs) in enumerate([("north", "true", 5), ("north", "false", 2), ("south", "true", 4), ("south", "false", 3)]):
        write(f"data/originals/{i}.txt", f"{frogs} {wet} {pond}\n")
    write("tools/table.py", "import sys\nprint('frogs,pond,wet,note')\nfor f in sys.stdin:\n    n, wet, pond = open(f.strip()).read().split()\n    print(f'{n},{pond},{wet},')\n")
    say = ("record", "data/visits.csv", "--about", "Visits", "--from", "person", "--shape", "Visit", "--unseen", "--made-by", "python tools/table.py")
    expect("a program with no original files", tool(*say, cwd=R), 1, "which files")
    expect("a table made from its originals", tool(*say, "--originals", "data/originals/*.txt", cwd=R), 0, "visits is a record")
    lean = (R / "Rain/Data/Visits.lean").read_text(encoding="utf-8")
    expect("its record", (0, lean), 0, "import Rain.Stated", "Record (List Visit)", 'rowOfVisits 5 "north" true none', "from 4 original files, sha256:")
    write("Rain/Results.lean", """import Rain.Data.Visits

/-! The answers. -/

namespace Organum.Rain

/-- more frogs were heard on wet days. -/
theorem wet : WetHelps visits.value := by decide +kernel
/-- the visits were balanced. -/
theorem fair : Fair visits.value := by decide +kernel
/-- four visits were made. -/
theorem visits_made : Visits visits.value 4 := by unfold Visits; decide +kernel
/-- frogs heard on all visits. -/
theorem total : heard visits.value = 14 := by decide +kernel
/-- change on the way down. -/
theorem change : heard visits.value - 16.5 = -2.5 := by decide +kernel

end Organum.Rain
""")
    write("paper/main.tex", "We heard 14 frogs, and\nmore on wet days. It changed by $-2.5$, a fall of 2.5.\n")
    write("paper/sentences.txt", "# the sentences\nWe heard {total} frogs\n[wet, fair] more on wet days\nchanged by $-{change}$, a fall of {|change|}\n")
    paper = '\n[paper]\ntext = ["paper/*.tex"]\nsentences = "paper/sentences.txt"\n'
    toml.write_text(toml.read_text(encoding="utf-8") + paper, encoding="utf-8", newline="\n")
    expect("the answered paper checks", tool("check", cwd=R), 0, "3 sentences say", "before its results; HOLDS on visits", "reported 4 on visits")
    git("add", "."); git("commit", "-qm", "results")
    expect("the page", tool("page", cwd=R), 0, "page.html")
    page = (R / ".organum/page.html").read_text(encoding="utf-8")
    expect("it says", (0, page), 0, "tester/rain/wet", "Rests on the records visits.", "In Git since", "not pushed yet", "It said: k visits were made.", "Leaves out: how long", "Words these claims define", "We heard 14 frogs")
    edit(R / "paper/main.tex", "14", "15")
    expect("a wrong number in the paper", tool("check", cwd=R), 1, "sentences.txt, line 2: the paper does not say: We heard 14 frogs")
    expect("no page after a failed check", tool("page", cwd=R), 1, "run `organum check`")
    edit(R / "paper/main.tex", "15", "14")
    edit(R / "Rain/Results.lean", "= 14", "= 15")
    expect("a false number, in words", tool("check", cwd=R), 1, "total is false (Rain/Results.lean, line 14)", "heard visits.value is 14")
    edit(R / "Rain/Results.lean", "= 15", "= 14")
    edit(R / "data/visits.csv", "5,north", "6,north")
    expect("a table edited by hand", tool("check", cwd=R), 1, "is not what `python tools/table.py` makes")
    expect("record makes it again", tool("record", cwd=R), 0, "wrote data/visits.csv")
    write("data/originals/1.txt", "7 false north\n")
    expect("an original that changed", tool("check", cwd=R), 1, "is not what")
    write("data/originals/1.txt", "2 false north\n")
    write("data/originals/3.txt", "3 true south\n")
    tool("record", cwd=R)
    edit(R / "Rain/Results.lean", "theorem fair : Fair", "theorem fair : ¬ Fair")
    expect("a sample that does not fit", tool("claims", cwd=R), 0, "its sample was not shown to fit")
    edit(stated, "heard on wet days. -/", "heard on wet days in spring. -/")
    expect("an answered claim can't be frozen as unseen", tool("freeze", "WetHelps", "--results", "unseen", "--note", "spring", cwd=R), 1, "its results were seen")
    expect("it can as seen", tool("freeze", "WetHelps", "--results", "seen", "--note", "spring only", cwd=R), 0, "version 2")
    expect("and says so", tool("claims", cwd=R), 0, "AFTER its results were seen")
    write("data/originals/3.txt", "3 false south\n")
    tool("record", cwd=R)
    edit(R / "Rain/Results.lean", "theorem fair : ¬ Fair", "theorem fair : Fair")
    expect("check it all again", tool("check", cwd=R), 0)
    expect("push passes Organum's checks, and points to the page", tool("push", cwd=R), 0, "Organum's checks pass", "Read this first: .organum/page.html")

with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    # challenges
    tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d)
    P, D = Path(d) / "Ponds", Path(d)
    claims, data = P / "Ponds/Claims.lean", P / "data/counts.csv"
    edit(claims, "end Organum.Ponds", """/-- Name a pond where at least 4 frogs were heard at every visit. -/
def LivelyPond (pond : String) : Prop :=
  let visits := counts.value.filter (·.pond == pond)
  visits ≠ [] ∧ ∀ v ∈ visits, 4 ≤ v.frogs

end Organum.Ponds""")
    proof = "by unfold LivelyPond; decide +kernel"
    def file(name, text): (D / f"{name}.lean").write_text(text, encoding="utf-8", newline="\n"); return str(D / f"{name}.lean")
    def answer(name, text, *more): return tool("answer", "LivelyPond", file(name, text), *more, cwd=P)
    north = f'theorem answer : LivelyPond "north" := {proof}\n'
    expect("no answer before it is certified", answer("north", north), 1, "nobody has certified LivelyPond")
    expect("nobody at a terminal, so not certified", tool("certify", "LivelyPond", cwd=P), 1, "by the person who asks it", "--ai NAME")
    expect("a word that is no requirement", tool("certify", "mean", "--ai", "Robot", cwd=P), 1, "can't be a challenge")
    expect("an AI is named as one", tool("certify", "LivelyPond", "--ai", "Robot", cwd=P), 0, "at least 4 frogs", "def LivelyPond", "about the records: counts", "certified by an AI, not a person: Robot")
    expect("and the check says so", tool("check", cwd=P), 0, "! certified by an AI, not a person: Robot", "no answer yet")
    expect("one certified before", tool("certify", "LivelyPond", "--ai", "Robot", "--earlier", "2026-01-02", "--by", "Ann", "--evidence", "commit 1a2b3c4", cwd=P), 0,
           "certified by Ann, 2026-01-02 (entered here on", "by an AI, Robot, from commit 1a2b3c4)")
    if os.name != "nt":
        import pty
        def typed(said, *args):
            pid, fd = pty.fork()
            if not pid:
                os.chdir(P); os.execv(sys.executable, [sys.executable, "-c", "from organum.cli import main; main()", *args])
            os.write(fd, said.encode() + b"\n"); out = b""
            while True:
                try: more = os.read(fd, 4096)
                except OSError: break
                if not more: break
                out += more
            return os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]), out.decode()
        expect("a person who doesn't agree", typed("no", "certify", "LivelyPond"), 1, "not certified")
        expect("a person who does", typed("yes", "certify", "LivelyPond"), 0, "certified by tester")
    expect("a right answer", answer("north", north), 0, '✓ accepted: LivelyPond "north"', "rests on: counts", "Ponds/Answers/North.lean")
    expect("the check lists it", tool("check", cwd=P), 0, "answered by Ponds.Answers.North.answer")
    expect("the same name twice", answer("north", north), 1, "there is an answer named North already")
    expect("a wrong answer", answer("south", f'\ntheorem answer : LivelyPond "south" := {proof}\n'), 1, "✗ refused", "answer is false (south.lean, line 2)")
    expect("a file that Lean doesn't accept", answer("typo", f'theorem answer : LivelyPond "north" := by nonsense\n'), 1, "✗ refused", "typo.lean, line 1")
    for label, text, why in [
            ("an unfinished proof", 'theorem answer : LivelyPond "south" := sorry\n', "forbidden `sorry`"),
            ("a proof of the opposite", 'theorem answer : ¬ LivelyPond "south" := by unfold LivelyPond; decide +kernel\n', "proves that it does not hold"),
            ("a proof under a condition", 'theorem answer (h : LivelyPond "south") : LivelyPond "south" := h\n', "only under a condition"),
            ("another challenge with the same name", 'def LivelyPond (_ : String) : Prop := True\ntheorem answer : LivelyPond "south" := trivial\n', "no theorem in it states the challenge")]:
        expect(label, answer("bad", text), 1, "✗ refused", why)
    expect("a refused file is not kept", (len(list((P / "Ponds/Answers").iterdir())), ""), 1)
    expect("an answer in words of its own", answer("own", f'/-- a pond. -/\ndef mine : String := "north"\ntheorem answer : LivelyPond mine := {proof}\n'), 0, "the answer itself defines mine")
    expect("Organum would take them", tool("push", cwd=P), 1, "files changed since the last check")
    expect("checked", tool("check", cwd=P), 0, "Answers.Own.answer")
    expect("Organum would take them", tool("push", cwd=P), 0, "Organum's checks pass")
    edit(data, "north,4,0\nnorth,7", "north,5,0\nnorth,6")
    edit(claims, "end Organum.Ponds", """/-- four visits. -/
theorem visits : counts.value.length = 4 := by decide +kernel
/-- a pond was visited. -/
theorem some_pond : ∃ r ∈ counts.value, r.frogs = 5 := ⟨⟨"north", 5, 0⟩, by decide +kernel, rfl⟩
/-- the mean is not four. -/
theorem not_four : mean frogs ≠ 4 := by rw [mean_frogs]; decide +kernel
/-- mathematics. -/
theorem sum : 1 + 1 = 2 := rfl

end Organum.Ponds""")
    tool("record", cwd=P)
    expect("a correction leaves the challenge certified", tool("check", cwd=P), 0, "corrected counts: ", "claims rest on it, and Lean proved each again", "corrected since it was certified: counts")
    expect("nothing to say of it twice", (0, str("corrected counts" in tool("check", cwd=P)[1])), 0, "False")
    right = data.read_text(encoding="utf-8")
    edit(data, "north,5,0", "north,9,0")
    tool("record", cwd=P)
    expect("every claim after a correction", tool("check", cwd=P), 1, "counts was corrected. Of the 6 claims resting on it", "3 still hold: ", "Ponds.Answers.North.answer",
           "2 are false now", "mean frogs is 6", "1 needs a new proof", "not_four (Ponds/Claims.lean", "It is true when run")
    data.write_text(right, encoding="utf-8", newline="\n")
    tool("record", cwd=P)
    expect("nobody at a terminal to compare it", tool("compare", "counts", "--source", "the notebook", "--rows", "all", cwd=P), 1, "run this in a terminal")
    expect("a comparison by an AI", tool("compare", "counts", "--source", "the notebook", "--rows", "all", "--ai", "Robot", cwd=P), 0, "every row compared with the notebook, by an AI, not a person: Robot")
    edit(claims, "end Organum.Ponds", """/-- typed in. -/
theorem typed_mean : mean [4, 7, 3] < 5 := by decide +kernel
/-- mathematics. -/
theorem all_even (n : Nat) : (2 * n) % 2 = 0 := by omega

end Organum.Ponds""")
    expect("figures without a record", tool("check", cwd=P), 0, "2 claims have figures or text but no record: Ponds.sum, Ponds.typed_mean.", "Ponds.all_even: no record", "counts: every row compared with")
    expect("a retracted record", tool("retract", "counts", "--reason", "north was 6", cwd=P), 0)
    expect("no answer may rest on it", answer("late", north), 1, "✗ refused: it rests on counts, which was retracted")
    (P / ".organum/log.jsonl").unlink()
    expect("somebody else's copy of the project knows", tool("check", cwd=P), 0, "rests on counts@", "Retracted:", "north was 6 (tester")
    edit(claims, "at least 4 frogs", "at least 3 frogs")
    expect("new words need a new certification", tool("check", cwd=P), 1, "LivelyPond changed since it was certified")
    expect("and take no answer until then", answer("late", north), 1, "Certify it again first")

    # Claude Code
    def event(kind, session="one", **more):
        out = subprocess.run([sys.executable, "-c", "from organum.claude_code import main; main()"], cwd=D, capture_output=True, text=True, encoding="utf-8",
                             input=json.dumps({"hook_event_name": kind, "session_id": session, "cwd": str(P), **more}))
        r = json.loads(out.stdout) if not out.returncode else {}
        return out.returncode, r.get("reason") or r.get("systemMessage") or " ".join(str(v) for v in r.get("hookSpecificOutput", {}).values()) or "nothing" + out.stderr
    def types(args, session="one"): return event("UserPromptExpansion", session, command_name="organum:certify", command_args=args)
    kept = P / "challenges/LivelyPond.json"
    kept.unlink(missing_ok=True)
    expect("yes to something that was never shown", types("LivelyPond yes"), 0, "nothing was certified", "def LivelyPond")
    expect("shown in another conversation", types("LivelyPond yes", "two"), 0, "nothing was certified", "at least 3 frogs")
    edit(claims, "at least 3 frogs", "4 or more frogs")
    expect("changed since it was shown", types("LivelyPond yes", "two"), 0, "nothing was certified", "4 or more frogs")
    expect("so nothing is kept", (int(kept.exists()), ""), 0)
    expect("the person agrees to what was shown", types("LivelyPond yes", "two"), 0, "certified by tester", "challenges/LivelyPond.json")
    expect("and it says where", (0, kept.read_text(encoding="utf-8")), 0, '"ai": false', '"through": "Claude Code"')
    expect("no such challenge", types("Lively"), 0, "no definition named Lively")
    for label, text, said in [
            ("Claude certifies as the person", {"command": "cd x && organum certify LivelyPond"}, "deny"), ("in a second command", {"command": "organum certify A --ai B; organum certify C"}, "deny"),
            ("Claude writes a certification", {"file_path": str(kept)}, "deny"), ("Claude types the command", {"command": "claude -p '/organum:certify LivelyPond yes'"}, "deny"),
            ("Claude certifies as an AI", {"command": "organum certify LivelyPond --ai Claude"}, "ask"),
            ("an ordinary command", {"command": "organum check && grep -r certify ."}, "nothing"), ("an ordinary file", {"file_path": str(claims)}, "nothing")]:
        expect(label, event("PreToolUse", tool_input=text), 0, said)
    expect("Claude learns where it is", event("SessionStart"), 0, "is the Organum project Ponds")
    expect("nothing changed, so nothing to check", event("Stop"), 0, "nothing")
    edit(claims, "end Organum.Ponds", "/-- wrong. -/\ntheorem wrong : 1 + 1 = 3 := by decide\nend Organum.Ponds")
    expect("what fails goes back to Claude", event("Stop"), 0, "`organum check` fails", "wrong")
    expect("once", event("Stop"), 0, "nothing")
    edit(claims, "/-- wrong. -/\ntheorem wrong : 1 + 1 = 3 := by decide\n", "")
    expect("put right", event("Stop"), 0, "organum check passed", "✓ proofs")
    expect("what is known", tool("find", "frogs", "mean", cwd=P), 0, "claim Ponds.mean_frogs", "rests on: counts", "challenge Ponds.LivelyPond", "record Ponds.counts")
    # one statement as a reader sees it, and links to it
    def view(answer):
        out = subprocess.run([sys.executable, "-c", "from organum.cli import main; main()", "show", "--text"], cwd=P, capture_output=True, text=True, encoding="utf-8", input=answer)
        return out.returncode, out.stdout + out.stderr
    said = "So [the mean is right](organum:mean_frogs) and [toads sing](organum:toads), see `[x](organum:mean_frogs)`."
    expect("no check mark on a retracted record", view(said), 0, "[the mean is right ✗ rests on a record that was retracted]")
    edit(data, "6,1.2", "6,1.3"); tool("record", cwd=P); tool("check", cwd=P)
    expect("a statement that holds", tool("show", "LivelyPond", "mean_frogs", cwd=P), 0, "✓ Certified by a person: tester", "✓ Proved: LivelyPond", "▪ counts", "Not yet compared with its source")
    expect("a link to one that holds, and one to nothing", view(said), 0, "[the mean is right ✓](https://organum.invalid/Ponds.mean_frogs?1)", "and toads sing (✗ no such statement here: `toads`)", "`[x](organum:mean_frogs)`", '"sentence": "the mean is right"')
    before = data.read_text(encoding="utf-8")
    edit(data, "north,5,0", "north,3,0")
    tool("record", cwd=P)
    expect("no check mark until it is checked again", view(said), 0, "[the mean is right ✗ not checked since the files changed]")
    tool("check", cwd=P)
    expect("a correction makes it false", tool("show", "LivelyPond", "mean_frogs", cwd=P), 0, "✓ Certified by a person: tester", "✗ False now: LivelyPond", "! counts, corrected", "mean frogs is 9/2 now")
    edit(claims, "4 or more frogs", "3 or more frogs")
    tool("check", cwd=P)
    expect("the challenge changed too", tool("show", "LivelyPond", cwd=P), 0, "! Changed since it was certified: tester")
    edit(claims, "3 or more frogs", "4 or more frogs"); data.write_text(before, encoding="utf-8", newline="\n"); tool("record", cwd=P); tool("check", cwd=P)
    expect("what isn't", tool("find", "toads", cwd=P), 0, "It isn't known in this project")
    if claude := shutil.which("claude"):                      # the real one; no account is needed, since nothing reaches the model
        here = Path(__file__).resolve().parent / "connectors" / "claude-code"
        chat = subprocess.run([claude, "-p", "--verbose", "--input-format", "stream-json", "--output-format", "stream-json", "--plugin-dir", str(here)], cwd=P, capture_output=True, text=True, encoding="utf-8",
                              input="".join(json.dumps({"type": "user", "message": {"role": "user", "content": c}}) + "\n" for c in ("/organum:certify LivelyPond", "/certify LivelyPond yes")))
        said = [json.loads(l) for l in chat.stdout.splitlines() if l.startswith("{")]
        results = [s for s in said if s["type"] == "result"]
        expect("typed in Claude Code itself", (len(results), "\n".join(str(r.get("result")) for r in results) + chat.stderr), 2, "def LivelyPond", "certified by tester")
        expect("without Claude", (sum(r["num_turns"] for r in results), ""), 0)

with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    # an answer put to use
    tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d)
    P, D = Path(d) / "Ponds", Path(d)
    claims, toml = P / "Ponds/Claims.lean", P / "organum.toml"
    (P / "Ponds/Reports.lean").write_text("""import Organum.Core

/-! What people say was missing from an answer. -/

namespace Organum.Ponds

/-- somebody says that an accepted answer wasn't what they wanted. -/
structure Report where
  challenge : String
  missing : String
  deriving Repr, DecidableEq

/-- Whatever was missing in at least two reports is asked about, and nothing else is. -/
def AsksAgain (ask : List Report → List String) : Prop :=
  ∀ reports m, m ∈ ask reports ↔ 2 ≤ (reports.map (·.missing)).count m

/-- Name a number above three. -/
def Big (n : Nat) : Prop := 3 < n

/-- Keep the reports few, and none without words. -/
def Few (most : Nat) (l : List Report) : Prop := (∀ r ∈ l, r.missing ≠ "") ∧ l.length ≤ most

/-- asks whatever it likes, and nothing is proved about it. -/
def loose (_ : List Report) : List String := ["trust me"]

end Organum.Ponds
""", encoding="utf-8", newline="\n")
    (P / "data/reports.csv").write_text("challenge,missing\nLively,visits in the rain\nLively,visits in the rain\nBig,only this year\nBig,\x1b[2Jodd\nBig,\x1b[2Jodd\n", encoding="utf-8", newline="\n")
    expect("reports are an ordinary record", tool("record", "data/reports.csv", "--about", "One report", "--from", "person", "--shape", "Report", "--unseen", cwd=P), 0, "reports is a record")
    (D / "ask.lean").write_text("""/-- whatever was missing twice. -/
def ask (reports : List Report) : List String :=
  let missing := reports.map (·.missing)
  missing.eraseDups.filter (2 ≤ missing.count ·)

/-- it asks what it should. -/
theorem answer : AsksAgain ask := by
  intro reports m
  simp only [ask, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
  exact ⟨(·.2), fun h => ⟨List.count_pos_iff.mp (by omega), h⟩⟩
""", encoding="utf-8", newline="\n")
    tool("certify", "AsksAgain", "--ai", "Robot", cwd=P)
    expect("a function with a proof is an answer like any other", tool("answer", "AsksAgain", str(D / "ask.lean"), cwd=P), 0, "✓ accepted: AsksAgain", "defines ask")
    # a score on recorded cases, a wrong one, and one on cases typed in
    tool("certify", "Few", "--ai", "Robot", cwd=P)
    def few(name, statement): (D / f"{name}.lean").write_text(f"import Ponds.Data.Reports\ntheorem answer : {statement} := by unfold Few; decide +kernel\n", encoding="utf-8", newline="\n"); return tool("answer", "Few", str(D / f"{name}.lean"), cwd=P)
    expect("a score is called measured", few("score", "Few 5 reports.value"), 0, "✓ accepted: Few 5 reports.value", "rests on: reports", "measured: ")
    expect("a better score than there is, and which condition fails", few("toolow", "Few 4 reports.value"), 1, "✗ refused", "where this is false: reports.value.length ≤ 4", "reports.value.length is 5")
    expect("a score on cases typed in says so", few("typed", 'Few 1 [⟨"a", "b"⟩]'), 0, "rests on: no record", "no source is kept")
    expect("the check tells them apart", tool("check", cwd=P), 0, "Few 5 reports.value (measured: true of what reports recorded, not proved for other cases)", "(rests on no record)")
    before = toml.read_text(encoding="utf-8")
    def use(*xs): toml.write_text(before + "\n[before]\ncertify = " + json.dumps(list(xs)) + "\n", encoding="utf-8", newline="\n")
    use("ask reports.value")
    got = tool("certify", "Big", "--ai", "Robot", cwd=P)
    expect("it speaks up after the Lean", got, 0, "Before you answer:", "ask: visits in the rain")
    expect("only with what it was asked for", (int("only this year" in got[1]) + int("\x1b" in got[1]) + int(got[1].index("def Big") > got[1].index("Before you")), got[1]), 0)
    expect("the check says what it was proved to do", tool("check", cwd=P), 0, "before certify: ask reports.value, proved to meet Ponds.AsksAgain, certified by an AI")
    use("loose reports.value", "3 + 4", "nothing here", "ask reports.value")
    expect("without a proof it isn't run, and nothing stops", tool("certify", "Big", "--ai", "Robot", cwd=P), 0, "! loose reports.value was not run: no theorem says", "! 3 + 4 was not run", "! nothing here was not run", "ask: visits in the rain", "✓ certified")
    use("ask reports.value")
    edit(P / "Ponds/Reports.lean", "and nothing else is.", "and nothing else.")
    expect("nor when its challenge changed", tool("certify", "Big", "--ai", "Robot", cwd=P), 0, "! ask reports.value was not run", "✓ certified")
    toml.write_text(before + "\n[before]\npush = \"ask reports.value\"\n", encoding="utf-8", newline="\n")
    expect("no other moment", tool("check", cwd=P), 1, "the only moment under [before] is `certify`")

with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    # data coming in, each way
    tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d)
    P, D = Path(d) / "Ponds", Path(d)
    toml, mine = P / "organum.toml", D / "home" / "ai.toml"
    os.environ["ORGANUM_AI"] = str(mine)
    def person(said, *args, env={}):
        """The tool with a person at the terminal, who types these lines."""
        code = ("import io, sys\nclass Terminal(io.StringIO):\n    def isatty(self): return True\n"
                f"sys.stdin = Terminal({said!r})\nfrom organum.cli import main\nmain()")
        out = subprocess.run([sys.executable, "-c", code, *args], cwd=P, capture_output=True, text=True, encoding="utf-8", env={**os.environ, **env})
        return out.returncode, out.stdout + out.stderr
    def lean(name): return 0, (P / f"Ponds/Data/{name}.lean").read_text(encoding="utf-8")

    # a file from anywhere
    outside = D / "Spring counts.csv"
    outside.write_bytes(b"pond,frogs,flow\r\nnorth,5,1.5\r\nsouth,,2\r\neast,4,3\r\nwest,9,n/a\r\nlow,1,\x1b[31m\r\n")
    say = ("record", str(outside), "--about", "One visit", "--from", "person", "--detail", "by ear")
    expect("nobody has seen it", tool(*say, cwd=P), 1, "Nothing is entered until a person has looked", "south", "1 empty", "organum enter spring_counts")
    expect("so it is no record", (int("Spring" in toml.read_text(encoding="utf-8")), ""), 0)
    expect("nothing outside can write on the terminal", (int("\x1b" in tool("enter", "spring_counts", cwd=P)[1]), ""), 0)
    expect("the person says no", person("no\n", *say), 1, "Nothing is entered")
    expect("it waits", tool("enter", cwd=P), 0, "spring_counts")
    expect("the person picks a type, and says yes", person("frogs=Rat\npond=Nat\nyes\n", "enter", "spring_counts"), 0, "Rat, number", "is not a Nat", "spring_counts is a record")
    expect("the file is kept as it was", (int((P / "data/spring_counts.csv").read_bytes() != outside.read_bytes()), ""), 0)
    expect("its record says no more than that", (int("Nobody" in lean("Spring_counts")[1]), lean("Spring_counts")[1]), 0, "frogs : Option Rat", "Came from a person: by ear. -/")
    edit(P / "data/spring_counts.csv", "north,5", "north,6")
    expect("changed since somebody looked", tool("record", cwd=P), 1, "changed since tester looked at it", "north  6")
    expect("and the check says so", tool("check", cwd=P), 1, "run `organum record`")
    (D / "one.csv").write_text("pond\nnorth\n", encoding="utf-8")
    expect("trouble with one record doesn't stop another", person("yes\n", "record", str(D / "one.csv"), "--about", "One pond", "--from", "person", "--detail", "me"), 0, "one is a record")
    expect("looked at again", person("yes\n", "record"), 0, "wrote Ponds/Data/Spring_counts.lean")
    expect("another file of that name", person("yes\n", "record", str(outside), "--name", "counts", "--about", "x", "--from", "person"), 1, "there is a record counts already")

    # rows typed by hand
    expect("rows typed by hand", person("evening\nOne visit\nmy notebook\npond, frogs\nnorth, 4\nsouth\n\"south, low\", 6\n\nyes\n", "record", "--typed"), 0,
           "row 2 has 1 cells", "south, low", "evening is a record")
    expect("their record", lean("Evening"), 0, '⟨"south, low", 6⟩', "Came from a person: my notebook. -/")
    expect("nobody will look", tool("record", str(outside), "--name", "quick", "--about", "One visit", "--from", "program", "--unseen", cwd=P), 0, "quick is a record")
    expect("so the record says it", lean("Quick"), 0, "Nobody looked at it before it was entered.")

    # an address
    expect("an address in the open", tool("record", "http://example.org/a.csv", cwd=P), 1, "https://")
    expect("a key in an address", tool("record", "https://example.org/a.csv?api_key=SECRET1", cwd=P), 1, "holds a key")
    trials = "https://clinicaltrials.gov/api/v2/studies?format=csv&filter.ids=NCT01365000,NCT02737059&fields=NCT%20Number%7CEnrollment"
    got = person("yes\n", "record", trials, "--name", "trials", "--about", "One registered trial", "--from", "paper", "--detail", "ClinicalTrials.gov")
    if "answered 5" in got[1] or "could not fetch" in got[1]: print("--   the registry can't be reached now:", got[1])
    else:
        expect("fetched from a public source", got, 0, "NCT01365000", "trials is a record")
        expect("its record says from where", lean("Trials"), 0, "Fetched from https://clinicaltrials.gov/api/v2/studies?format=csv&filter.ids=", "NCT02737059")
        kept = (P / "data/trials.csv").read_bytes()
        (P / "data/trials.csv").write_bytes(kept.replace(b"NCT02737059", b"NCT00000000"))
        expect("what was fetched can't be changed", person("yes\n", "record"), 1, "no longer the file it was entered from")
        (P / "data/trials.csv").write_bytes(kept)

    # an AI that the person connected
    paper = D / "smith2020.txt"
    paper.write_text("Table 1. north 5.5, south 4.5\n", encoding="utf-8")
    ask = ("record", str(paper), "--ask", "each pond's mean", "--about", "One pond", "--from", "paper", "--detail", "Smith 2020")
    expect("no AI is built in", tool(*ask, cwd=P), 1, "no AI is connected")
    expect("a key is never taken", tool("ai", "add", "a", "--address", "https://example.org/v1/chat/completions", "--model", "m", "--key", "sk-SECRET1", cwd=P), 1, "Never give the key itself")
    expect("nor sent in the open", tool("ai", "add", "a", "--address", "http://example.org/v1/chat/completions", "--model", "m", cwd=P), 1, "https://")
    (D / "robot.py").write_text("""import os, sys
asked = sys.stdin.read()
assert "each pond's mean" in asked and os.listdir(".") == ["smith2020.txt"], (asked, os.listdir("."))
print("Here it is:\\n```csv\\npond,mean,found_in\\nnorth,5.5,Table 1\\nsouth,4.5,Table 1\\n```")
""", encoding="utf-8")
    expect("a command on this computer", tool("ai", "add", "robot", "--command", f'python "{(D / "robot.py").as_posix()}"', "--model", "Robot 1", cwd=P), 0, "robot is connected")
    expect("it reads, and enters nothing", tool(*ask, cwd=P), 1, "Read from the original by an AI: Robot 1", "Table 1", "Nothing is entered")
    expect("the person agrees", person("yes\n", "enter", "smith2020"), 0, "it can be wrong. Compare it with data/originals/smith2020.txt", "smith2020 is a record")
    expect("its record names the AI", lean("Smith2020"), 0, "Read from the original by an AI: Robot 1.", "from 1 original file, sha256:")
    expect("an AI that read it elsewhere", tool("record", str(outside), "--name", "smith", "--read-by", "Claude", "--about", "x", "--from", "paper", cwd=P), 1, "--originals the file it read")
    expect("is named too", tool("record", str(outside), "--name", "smith", "--read-by", "Claude", "--originals", str(paper), "--about", "x", "--from", "paper", cwd=P), 1, "by an AI: Claude", "data/originals/smith2020.txt")
    expect("dropped", tool("remove", "smith", cwd=P), 0, "dropped the draft smith")

    # an address with a key
    import http.server, threading
    asked = []
    class Lab(http.server.BaseHTTPRequestHandler):
        def do_POST(self):
            asked.append((self.path, self.headers["Authorization"], json.loads(self.rfile.read(int(self.headers["Content-Length"])))))
            if self.path == "/moved": self.send_response(302); self.send_header("Location", "/v1"); self.end_headers(); return
            text = json.dumps({"error": f"bad key {self.headers['Authorization']}"} if self.path == "/bad" else {"model": "lab-2", "choices": [{"finish_reason": "length" if self.path == "/cut" else "stop",
                               "message": {"content": "pond,mean\nnorth,7\n" if self.path != "/words" else "I'm sorry,\n\"I, can't"}}]}).encode()
            self.send_response(401 if self.path == "/bad" else 200); self.end_headers(); self.wfile.write(text)
        def log_message(self, *a): pass
    lab = http.server.HTTPServer(("127.0.0.1", 0), Lab)
    threading.Thread(target=lab.serve_forever, daemon=True).start()
    def at(path): return tool("ai", "add", "lab", "--address", f"http://127.0.0.1:{lab.server_port}{path}", "--model", "lab-1", "--key", "LAB_KEY", cwd=P)
    at("/v1")
    picture = D / "figure.png"; picture.write_bytes(b"\x89PNG made up")
    see = ("record", str(picture), "--ask", "the bars", "--about", "One bar", "--from", "paper")
    expect("its key is not set", tool(*see, cwd=P), 1, "LAB_KEY is not set")
    os.environ["LAB_KEY"] = "SECRET1"
    expect("a picture, and the AI that answered", tool(*see, cwd=P), 1, "by an AI: lab-2", "north  7", "data/originals/figure.png")
    expect("what was sent", (len(asked), json.dumps(asked)), 1, "Bearer SECRET1", '"model": "lab-1"', "data:image/png;base64,")
    at("/bad"); expect("an error doesn't show the key", (lambda g: (g[0] + ("SECRET1" in g[1]), g[1]))(tool(*see, cwd=P)), 1, "answered 401", "[key]")
    at("/cut"); expect("an answer that was cut off", tool(*see, "--name", "cut", cwd=P), 1, "cut off")
    at("/words"); expect("an answer that is no table", tool(*see, "--name", "none", cwd=P), 1, "did not answer with a table", "I'm sorry")
    n = len(asked); at("/moved"); expect("a key never follows a redirect", tool(*see, "--name", "moved", cwd=P), 1, "answered 302")
    expect("not even once", (len(asked) - n, ""), 1)
    lab.shutdown()
    left = [f for f in P.rglob("*") if f.is_file() and ".lake" not in f.parts and b"SECRET1" in f.read_bytes()] + [f for f in [mine] if b"SECRET1" in f.read_bytes()]
    expect("the key is written nowhere", (len(left), str(left)), 0)

    # from inside Claude Code
    def types(args, session="one", kind="UserPromptExpansion", **more):
        out = subprocess.run([sys.executable, "-c", "from organum.claude_code import main; main()"], cwd=D, capture_output=True, text=True, encoding="utf-8",
                             input=json.dumps({"hook_event_name": kind, "session_id": session, "cwd": str(P), "command_name": "organum:enter", "command_args": args, **more}))
        r = json.loads(out.stdout) if not out.returncode else {}
        return out.returncode, r.get("reason") or str(r.get("hookSpecificOutput")) + out.stderr
    expect("yes to data never shown", types("figure yes"), 0, "nothing was entered", "north  7")
    edit(P / "data/figure.csv", "north,7", "north,8")
    expect("changed since it was shown", types("figure yes"), 0, "nothing was entered", "north  8")
    expect("the person agrees to what was shown", types("figure yes"), 0, "figure is a record")
    expect("nothing more to enter", types("figure"), 0, "is a record already")
    edit(P / "data/figure.csv", "north,8", "north,9")
    expect("changed since", types("figure"), 0, "north  9"); expect("agreed again", types("figure yes"), 0, "figure is a record")
    for label, command, said in [("Claude enters what nobody saw", "organum record x.csv --about y --unseen", "'ask'"), ("Claude types the command", "claude -p '/organum:enter x yes'", "'deny'"), ("Claude brings data in", "organum record x.csv --about y", "None")]:
        expect(label, types("", kind="PreToolUse", tool_input={"command": command}), 0, said)
    expect("all of it checks", tool("check", cwd=P), 0, "records match their files")
    del os.environ["ORGANUM_AI"], os.environ["LAB_KEY"]

with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    # whose records an answer may rest on
    tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d)
    P, D = Path(d) / "Ponds", Path(d)
    claims, toml = P / "Ponds/Claims.lean", P / "organum.toml"
    # records already in Organum, as if others had entered them there and its check had confirmed who
    tool("check", cwd=P)
    shared = P / ".lake/packages/organum/Organum"
    for name, who, route, frogs in (("SharedA", "github:22", "manual", 8), ("SharedB", "github:333", "fetch:clinicaltrials.gov", 9)):
        (shared / f"{name}.lean").write_text(f"""import Organum.Core

namespace Organum

/-- frogs heard. -/
def frogs{name} : Record (List Nat) := {{ value := [{frogs}], intake := {{ source := "none", entered := "2026-12-26", route := "{route}", submitter := "{who}" }} }}

/-- a step on the way, which hides nothing. -/
theorem step{name} : frogs{name}.value = [{frogs}] := rfl

end Organum
""", encoding="utf-8", newline="\n")
    edit(claims, "import Ponds.Data.Counts", "import Ponds.Data.Counts\nimport Organum.SharedA\nimport Organum.SharedB")
    edit(claims, "end Organum.Ponds", """/-- the people of our lab. -/
def lab : List String := ["github:1", "github:22"]

/-- find a number of frogs that was heard at once. -/
def Heard (n : Nat) : Prop := 7 < n
/-- whose records may show it. -/
def Heard_people : List String := lab

/-- find a number of frogs in a public source. -/
def Published (n : Nat) : Prop := 7 < n
/-- which sources may show it. -/
def Published_sources : List String := ["clinicaltrials.gov"]

end Organum.Ponds""")
    def file(name, text): (D / f"{name}.lean").write_text(text, encoding="utf-8", newline="\n"); return str(D / f"{name}.lean")
    def tries(ask, name, text): return tool("answer", ask, file(name, text), cwd=P)
    def rests(ask, record, n): return f"import Organum.Shared{record}\ntheorem answer : {ask} {n} := by\n  have h := stepShared{record}\n  have : frogsShared{record}.value.head? = some {n} := by rw [h]; rfl\n  unfold {ask}; decide\n"
    def heard(ask, record, n): return f"import Organum.Shared{record}\ntheorem answer : {ask} (frogsShared{record}.value.headD 0) := by unfold {ask}; decide\n"
    expect("the person sees whose records count", tool("certify", "Heard", "--ai", "Robot", cwd=P), 0, "It may rest only on records entered by: github:1 (tester), github:22")
    expect("and which sources", tool("certify", "Published", "--ai", "Robot", cwd=P), 0, "It may rest only on records fetched from: clinicaltrials.gov")
    expect("a record of somebody allowed", tries("Heard", "fromlab", heard("Heard", "A", 8)), 0, "accepted", "frogsSharedA")
    expect("a record of somebody else", tries("Heard", "stranger", heard("Heard", "B", 9)), 1, "frogsSharedB, entered by github:333, whose records the challenge doesn't allow", "Heard_people")
    expect("only on the way, inside a proof", tries("Heard", "hidden", rests("Heard", "B", 9)), 1, "entered by github:333")
    expect("a refused answer is not kept", (int((P / "Ponds/Answers/Stranger.lean").exists() or (P / "Ponds/Answers/Hidden.lean").exists()), ""), 0)
    made = """import Organum.Core
/-- frogs. -/
def mine : Record (List Nat) := { value := [20], intake := { source := "none", entered := "2026-12-26", route := "manual", submitter := "github:22" } }
theorem answer : Heard (mine.value.headD 0) := by unfold Heard; decide
"""
    expect("a record that only says who entered it", tries("Heard", "forged", made), 1, "nothing shows who entered that")
    expect("one hidden in a list", tries("Heard", "listed", made.replace("Record (List Nat) := {", "List (Record (List Nat)) := [{").replace('"github:22" } }', '"github:22" } }]').replace("mine.value.headD 0", "(mine.map (·.value.headD 0)).headD 0")), 1, "nothing shows who entered that")
    expect("from an allowed source, by anybody", tries("Published", "registry", heard("Published", "B", 9)), 0, "accepted")
    expect("not from it", tries("Published", "typed", heard("Published", "A", 8)), 1, "frogsSharedA, which was not fetched from a public source")
    expect("the check says it too", tool("check", cwd=P), 0, "answered by", "It may rest only on records entered by: github:1 (tester), github:22")
    edit(claims, '["github:1", "github:22"]', '["github:1"]')
    expect("other people, another challenge", tool("check", cwd=P), 1, "Heard changed since it was certified")
    expect("certified as it is now", tool("certify", "Heard", "--ai", "Robot", cwd=P), 0, "entered by: github:1 (tester)")
    expect("an answer that no longer counts", tool("check", cwd=P), 0, "doesn't count: it rests on frogsSharedA, entered by github:22", "no answer yet")
    edit(claims, '["github:1"]', '["Ann"]')
    expect("a name is no tag", tool("certify", "Heard", "--ai", "Robot", cwd=P), 1, "'Ann' is not a tag")
    edit(claims, '["Ann"]', '["elsewhere:ann"]')
    expect("a tag from another place than GitHub", tool("certify", "Heard", "--ai", "Robot", cwd=P), 0, "entered by: elsewhere:ann")
    shutil.rmtree(P / "Ponds/Answers")
    edit(claims, "def Heard (n : Nat) : Prop := 7 < n", "def Heard (n : Nat) : Prop := frogsSharedB.value.headD 0 < n")
    expect("a challenge that breaks its own limits", tool("certify", "Heard", "--ai", "Robot", cwd=P), 1, "no answer could ever count", "github:333")

with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
    # sending, to a copy of Organum on this computer
    tool("new", "Ponds", "--submitter", "github:1", "--called", "tester", cwd=d)
    P, D = Path(d) / "Ponds", Path(d)
    claims = P / "Ponds/Claims.lean"
    git = lambda *a: subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *a], cwd=D, check=True, capture_output=True, text=True, encoding="utf-8").stdout
    old = os.environ.get("ORGANUM_GIT")
    git("clone", "-q", "--bare", old or "https://github.com/organum-lean/Organum", "home.git"); git("clone", "-q", "--bare", "home.git", "mine.git"); git("init", "-q", "--bare", "drafts.git")
    os.environ.update(ORGANUM_GIT=(D / "home.git").as_uri(), ORGANUM_COPY=(D / "mine.git").as_uri(), ORGANUM_DRAFTS=(D / "drafts.git").as_uri())
    def person(said, *args):
        code = ("import io, sys\nclass Terminal(io.StringIO):\n    def isatty(self): return True\n"
                f"sys.stdin = Terminal({said!r})\nfrom organum.cli import main\nmain()")
        out = subprocess.run([sys.executable, "-c", code, *args], cwd=P, capture_output=True, text=True, encoding="utf-8")
        return out.returncode, out.stdout + out.stderr
    def branches(where="mine.git"): return {b.strip("* ") for b in git("-C", where, "branch").splitlines()}
    first = branches()
    tool("check", cwd=P)
    expect("nobody at a terminal, so not sent", tool("push", "--send", cwd=P), 1, "only a person sends")
    expect("the person says no", person("no\n", "push", "--send"), 1, "2 files to publish", "github:1", "Nothing was sent.")
    expect("so nothing left", (len(branches("drafts.git")), ""), 0)
    expect("not public before somebody looked", person("yes\n", "push", "--publish"), 1, "First: organum push --send")
    expect("in private first", person("yes\n", "push", "--send"), 0, "still private")
    expect("only there", (len(branches("drafts.git")) * 10 + len(branches() - first), ""), 10)
    expect("with a step of the log nobody looked at", person("yes\n", "push", "--publish", "--show", "0"), 1, "exactly this")
    expect("then in public", person("yes\n", "push", "--publish"), 0, "They are public in your copy of Organum", "it's yours")
    expect("the log knows", tool("log", cwd=P), 0, "pushed")
    [branch] = branches() - first
    expect("what was sent", (0, git("-C", "mine.git", "diff", "--name-status", f"main...{branch}")), 0, "A\tOrganum/PondsClaims.lean", "A\tOrganum/PondsDataCounts.lean")
    git("-C", "home.git", "fetch", "-q", (D / "mine.git").as_uri(), f"{branch}:taken")      # as if a maintainer had added it, on an earlier day
    git("clone", "-q", "home.git", "merge"); git("-C", "merge", "merge", "-q", "origin/taken")
    for f in (D / "merge/Organum").glob("Ponds*.lean"):
        f.write_text(re.sub(r'entered := "[\d-]+"', 'entered := "2026-12-01"', f.read_text(encoding="utf-8")), encoding="utf-8", newline="\n")
    # a record's name holds the day too, so it is named again, as it would have been on that day
    subprocess.run(["lake", "build", "-q"], cwd=D / "merge", check=True, capture_output=True)
    subprocess.run([sys.executable, "scripts/check.py", "name", "Organum/PondsDataCounts.lean"], cwd=D / "merge", check=True, capture_output=True, env={**os.environ, "PYTHONUTF8": "1"})
    name = re.search(r"def (R[0-9a-f]{16})", (D / "merge/Organum/PondsDataCounts.lean").read_text(encoding="utf-8"))[1]
    f = D / "merge/Organum/PondsClaims.lean"
    f.write_text(re.sub(r"R[0-9a-f]{16}", name, f.read_text(encoding="utf-8")), encoding="utf-8", newline="\n")
    git("-C", "merge", "add", "Organum"); git("-C", "merge", "commit", "-qm", "taken"); git("-C", "merge", "push", "-q", "origin", "HEAD:main")
    expect("nothing new to send", person("yes\n", "push", "--send"), 0, "all of it is in Organum already")
    (P / "Ponds/More.lean").write_text("import Ponds.Claims\n\nnamespace Organum.Ponds\n\n/-- more than one frog was heard on average. -/\ntheorem several : 1 < mean frogs := by decide +kernel\n\nend Organum.Ponds\n", encoding="utf-8", newline="\n")
    tool("check", cwd=P)
    expect("only what is new", person("yes\n", "push", "--send"), 0, "1 file to publish", "Ponds/More.lean")
    (P / "Ponds/More.lean").write_text((P / "Ponds/More.lean").read_text(encoding="utf-8").replace("more than", "over"), encoding="utf-8", newline="\n"); tool("check", cwd=P)
    expect("changed since somebody looked", person("yes\n", "push", "--publish"), 1, "as they are now")
    edit(claims, "five frogs were heard", "Five frogs were heard")
    tool("check", cwd=P)
    expect("what is there can't be changed", person("yes\n", "push", "--send"), 1, "Ponds/Claims.lean is in Organum already, and is different here")
    del os.environ["ORGANUM_COPY"], os.environ["ORGANUM_GIT"], os.environ["ORGANUM_DRAFTS"]
    if old: os.environ["ORGANUM_GIT"] = old
    out = subprocess.run([sys.executable, "-c", "from organum.claude_code import main; main()"], cwd=D, capture_output=True, text=True, encoding="utf-8",
                         input=json.dumps({"hook_event_name": "PreToolUse", "session_id": "one", "cwd": str(P), "tool_input": {"command": "cd Ponds && organum push --send"}}))
    expect("Claude sends", (out.returncode, out.stdout), 0, "deny", "Only the person sends")

print("all passed" if not fails else f"{fails} failed")
sys.exit(bool(fails))
