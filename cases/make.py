"""Writes the cases in this folder. What is expected is written here by hand, except for the fingerprints, which are what this tool gave when the case
was made. Every key is made for one case and thrown away, so the cases can't be made the same twice: change this file, run it, and
look at what became different. `python cases/make.py`"""
import base64, copy, json, os, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from organum import case as tried, keys, share      # noqa: E402
from organum.project import find_lean        # noqa: E402

ONE = "1" * 32
OK = {"verdict": "accept"}
NO = {"verdict": "refuse"}


def case(kind, name, about, given, expect):
    f = HERE / kind / f"{name}.json"
    f.parent.mkdir(exist_ok=True)
    f.write_text(json.dumps({"about": about, "kind": kind, "given": given, "expect": expect}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


# ---------------------------------------------------------------- answers

def record(name, about, values, route="manual"):
    return f'/-- {about}. -/\ndef {name} : Record (List Nat) :=\n  {{ value := {values}, intake := {{ source := "none", entered := "2026-12-29", route := "{route}", submitter := "{ONE}" }} }}\n'


def library(counts="[3, 5, 8]", more="5 < n", words="find a number above five"):
    return f"""import Organum.Core

namespace Organum.Ponds

{record("counts", "frogs heard on three evenings", counts)}
{record("other", "frogs heard at another pond", "[2, 9]")}
{record("simulated", "frogs that a program made up", "[4, 6]", "run: python frogs.py")}
/-- {words}. -/
def More (n : Nat) : Prop := {more}

/-- find a number of frogs that was heard on one of the evenings. -/
def Heard (n : Nat) : Prop := n ∈ counts.value

/-- find a number of frogs that the program made up. -/
def MadeUp (n : Nat) : Prop := n ∈ simulated.value

end Organum.Ponds
"""


def answers():
    P, L = "Organum.Ponds.", library()
    counts, other, simulated = P + "counts", P + "other", P + "simulated"
    def a(name, about, challenge, text, expect, lib=L, certified=L, wrong=()):
        case("answer", name, about, {"library": lib, "certified": certified, "challenge": P + challenge, "answer": text + "\n", "wrong": list(wrong)}, expect)
    eight, five = "theorem answer : More 8 := by unfold More; decide", "theorem answer : Heard 5 := by unfold Heard; decide"
    a("proved", "a right answer that needs no record", "More", eight, {**OK, "records": [], "ran": []})
    a("rests-on-a-record", "the record behind an answer is named", "Heard", five, {**OK, "records": [counts], "ran": []})
    a("rests-on-a-run", "it is said that an answer rests on what a program gave", "MadeUp", "theorem answer : MadeUp 6 := by unfold MadeUp; decide", {**OK, "records": [simulated], "ran": [simulated]})
    named = L.replace("/-- find a number above five", "/-- numbers with a source. -/\nabbrev Sourced := Record (List Nat)\n\n" + record("third", "frogs heard at a third pond", "[9]").replace("Record (List Nat)", "Sourced") + "\n/-- find a number above five")
    a("record-under-another-type-name", "a record is named too when its type goes by another name", "More",
      "theorem answer : More (third.value.headD 0) := by unfold More; decide", {**OK, "records": [P + "third"], "ran": []}, lib=named, certified=named)
    a("for-somebody-who-is-not-there", "a proof about every member of an empty type shows nothing", "Heard", "theorem answer (x : Empty) : Heard 4 := x.elim", NO)
    a("record-on-the-way", "a record that only the proof uses is named too", "More",
      "theorem answer : More 9 := by\n  have h : 9 ∈ other.value := by decide\n  have k : ∀ x ∈ other.value, x = 9 → 5 < x := by decide\n  exact k 9 h rfl", {**OK, "records": [other], "ran": []})
    a("leans-own-assumptions", "a proof may use the three assumptions that Lean itself comes with", "More",
      "theorem answer : More 8 := by\n  unfold More\n  rcases Classical.em (5 < 8) with h | h\n  · exact h\n  · exact absurd (by decide) h", OK)
    a("nobody-certified", "without a certification an answer means nothing", "More", eight, NO, certified=None)
    a("challenge-changed", "the challenge says something else than what was certified", "More", eight, NO, certified=library(more="6 < n"))
    a("words-changed", "the words above the challenge are part of what was certified", "More", eight, NO, certified=library(words="find a number above six"))
    a("record-corrected", "a corrected record doesn't change the challenge that speaks of it", "Heard", five, {**OK, "records": [counts]}, certified=library(counts="[3, 5, 9]"))
    a("false", "a statement that isn't true", "More", "theorem answer : More 3 := by unfold More; decide", NO)
    a("unfinished", "a proof with a gap", "More", "theorem answer : More 3 := by sorry", NO)
    a("own-assumption", "a proof that assumes what it should show", "More", "axiom mine : More 3\ntheorem answer : More 3 := mine", NO)
    a("trusts-a-compiler", "a proof that takes a compiled program's word for it", "More", "theorem answer : More 8 := by unfold More; native_decide", NO)
    a("extra-condition", "a proof under a condition that the challenge doesn't have", "More", "theorem answer (h : 5 < 3) : More 3 := h", NO)
    a("another-meaning", "a proof of something else under the challenge's name", "More", "def More (_ : Nat) : Prop := True\ntheorem answer : More 3 := trivial", NO)
    a("another-challenge", "a proof of another challenge", "Heard", eight, NO)
    a("wrong-record", "whoever entered the record marked it as wrong", "Heard", five, NO, wrong=[counts])
    a("wrong-record-on-the-way", "the same for a record that only the proof uses", "More",
      "theorem answer : More 9 := by\n  have h : 9 ∈ other.value := by decide\n  have k : ∀ x ∈ other.value, x = 9 → 5 < x := by decide\n  exact k 9 h rfl", NO, wrong=[other])
    a("another-wrong-record", "a wrong record that the answer doesn't rest on", "Heard", five, {**OK, "records": [counts]}, wrong=[other])


def fingerprints():
    P = "Organum.Ponds."
    def f(name, about, what, lib):
        case("fingerprint", name, about, g := {"library": lib, "name": P + what}, tried.fingerprint(g))
    f("record", "a record", "counts", library())
    f("record-changed", "the same record with one other number", "counts", library(counts="[3, 5, 9]"))
    f("challenge", "a challenge", "Heard", library())
    f("challenge-record-changed", "a challenge whose record was corrected: the same fingerprint", "Heard", library(counts="[3, 5, 9]"))
    f("challenge-definition-changed", "a challenge that asks something else", "More", library(more="6 < n"))
    a, b, c, d = (json.loads((HERE / "fingerprint" / f"{n}.json").read_text(encoding="utf-8"))["expect"]["fingerprint"] for n in ("record", "record-changed", "challenge", "challenge-record-changed"))
    assert a != b and c == d


# ---------------------------------------------------------------- facts, marks and keys

def facts():
    good = {"source": "none", "entered": "2026-12-29", "route": "manual", "submitter": ONE}
    case("intake", "typed-by-hand", "an entry that says how it came in", good, {**OK, "ran": False})
    case("intake", "a-run", "an entry that is what a program gave", {**good, "route": "run: python dice.py seed.txt"}, {**OK, "ran": True})
    case("intake", "no-maker", "an entry that doesn't say who made it", {**good, "submitter": ""}, NO)
    case("intake", "no-source", "an entry that leaves its source blank, instead of `none` or `unknown`", {**good, "source": ""}, NO)
    case("intake", "unknown-way", "an entry that came in by a way without a name of its own", {**good, "route": "somehow"}, {**OK, "ran": False})
    case("intake", "unknown-source", "an entry that says that its source isn't known", {**good, "source": "unknown"}, {**OK, "ran": False})
    run = {"command": "python dice.py seed.txt", "language": "Python", "version": "3.13.1", "code": [{"file": "dice.py", "fingerprint": "a" * 64}],
           "inputs": [{"file": "seed.txt", "fingerprint": "b" * 64}], "output": "c" * 64, "who": ONE, "day": "2026-12-29"}
    case("run", "complete", "a run with everything needed to repeat it", run, OK)
    case("run", "nothing-read", "a program needn't read a file", {**run, "inputs": []}, OK)
    case("run", "no-version", "a run that leaves its version blank", {**run, "version": ""}, NO)
    case("run", "unknown-version", "a run that says that its version isn't known", {**run, "version": "unknown"}, OK)
    case("run", "no-program", "a run that doesn't name the file of its program", {**run, "code": []}, NO)
    case("run", "input-without-fingerprint", "a file that could be exchanged without anybody seeing it", {**run, "inputs": [{"file": "seed.txt", "fingerprint": ""}]}, NO)
    mark = {"record": "Organum.Ponds.counts", "reason": "the sensor was broken", "who": ONE, "day": "2026-12-29", "replacement": None}
    case("mark", "by-its-maker", "whoever entered a record says it is wrong, and it is for everybody", {"owner": ONE, "retraction": mark}, {**OK, "counts": True})
    case("mark", "by-somebody-else", "an objection is shown and doesn't count for everybody", {"owner": "2" * 32, "retraction": mark}, {**OK, "counts": False})
    case("mark", "no-reason", "a mark that doesn't say why counts too", {"owner": ONE, "retraction": {**mark, "reason": ""}}, {**OK, "counts": True})
    case("mark", "no-day", "and so does one without a day", {"owner": ONE, "retraction": {**mark, "day": ""}}, {**OK, "counts": True})
    case("mark", "replaced-by-itself", "a record can't be its own replacement", {"owner": ONE, "retraction": {**mark, "replacement": mark["record"]}}, NO)


def times(k, since): return {**k, "since": since}


def the_keys():
    A, B, C, X = (keys.fresh() for _ in range(4))      # hers, her spare, her next one, and a stranger's
    DAY1, DAY5, DAY9 = "2026-12-01T00:00:00Z", "2026-12-05T00:00:00Z", "2026-12-09T00:00:00Z"
    tag = keys.tag(A[1])
    case("tag", "tag", "a maker's tag is a fingerprint of their first public key", {"key": A[1]}, {"tag": tag})
    first = [{"key": A[1], "spare": B[1], "since": DAY1}]
    def change(by, new=None):
        chain = [*first, {"key": C[1], "spare": "", "since": DAY5, **(new or {})}]
        return [*first, {**chain[-1], "signature": keys.sign(by[0], keys.announced(chain), keys.CHANGE)}]
    def s(name, about, chain, by, expect, purpose=keys.ENTRY, alter=None, t=tag):
        text = json.dumps({"maker": {"tag": t, "called": "Ann", "keys": chain}, "says": "three frogs"})
        sig = keys.sign(by[0], text.encode(), purpose)
        case("signed", name, about, {"entry": alter(text) if alter else text, "signature": sig}, expect)
    s("by-its-maker", "signed with the maker's key", first, A, OK)
    s("changed-afterwards", "one word is different from what was signed", first, A, NO, alter=lambda t: t.replace("three", "four"))
    s("by-somebody-else", "signed with a stranger's key", first, X, NO)
    s("by-the-spare", "the spare key may announce a new key and nothing else", first, B, NO)
    s("another-purpose", "a signature made for something else", first, A, NO, purpose=keys.CHANGE)
    s("not-the-first-key", "the tag is not the fingerprint of the first key", [{"key": X[1], "spare": "", "since": DAY1}], X, NO)
    s("new-key", "a new key that the old one announced", change(A), C, OK)
    s("new-key-by-the-spare", "a new key that the spare key announced", change(B), C, OK)
    s("new-key-by-a-stranger", "a new key that neither of them announced", change(X), C, NO)
    s("old-key-after-a-change", "signed with the old key though a new one is named", change(A), A, NO)
    moved = change(A); moved[1] = times(moved[1], DAY9)
    s("announcement-changed", "the day of the change is not the one that was signed", moved, C, NO)
    s("change-before-the-first", "a key that takes over before the one it follows", change(A, {"since": "2026-11-01T00:00:00Z"}), C, NO)
    a, c, x = ({"key": k[1], "spare": "", "since": d, "bySpare": False} for k, d in ((A, DAY1), (C, DAY5), (X, DAY1)))
    def k(name, about, known, offered, time, expect): case("key", name, about, {"known": known, "offered": offered, "time": time}, expect)
    k("first-seen", "a maker nobody has heard of yet", [], [a], DAY5, OK)
    k("known", "the key that is known", [a], [a], DAY9, OK)
    k("newer", "a newer key of the same maker", [a], [a, c], DAY9, OK)
    k("old-work", "work from before the change, signed with the old key", [a, c], [a], "2026-12-03T00:00:00Z", OK)
    k("old-key-later", "work signed with the old key after the change", [a, c], [a], DAY9, NO)
    k("old-key-that-day", "the old key ends at the very moment the new one starts", [a, c], [a], DAY5, NO)
    k("another-key", "another key under the same tag", [a], [x], DAY9, NO)
    k("another-change", "a different change of key than the one that is known", [a, c], [a, {**x, "since": DAY5}], DAY9, NO)
    by_spare = {**x, "since": DAY5, "bySpare": True}
    k("two-changes", "two changes of key, both announced by the old key: neither counts", [[a, c], [a, {**x, "since": DAY5}]], [a, c], DAY9, NO)
    k("the-spare-decides", "of two changes of key, the one that the spare key announced counts", [[a, c], [a, by_spare]], [a, by_spare], DAY9, OK)
    k("against-the-spare", "and the other one doesn't", [[a, c], [a, by_spare]], [a, c], DAY9, NO)
    k("the-spare-came-later", "also when the other one was known first", [a, c], [a, by_spare], DAY9, OK)


# ---------------------------------------------------------------- published files

def files():
    from organum.project import Project
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        d = Path(d).resolve()
        p = tried.started(d / "Ponds", "import Organum.Core\n\nnamespace Organum.Ponds\n\n/-- find a number above five. -/\ndef More (n : Nat) : Prop := 5 < n\n\nend Organum.Ponds\n")
        os.chdir(p.root)
        from organum import cli
        def go(*a):
            sys.argv = ["organum", *a]
            try: cli.main()
            except SystemExit as e: assert not e.code, a
        (d / "counts.csv").write_text("evening,frogs\n1,3\n2,5\n", encoding="utf-8")
        go("record", str(d / "counts.csv"), "--about", "frogs heard on two evenings", "--from", "person", "--unseen")
        go("certify", "More", "--ai", "the test set")
        go("check")
        (p.root / "publication.json").write_text(json.dumps({"declared": {"licence": "CC-BY-4.0", "mayShare": True, "noIndividuals": True, "noClosedTopics": True, "ais": []}}), encoding="utf-8")
        b = share.make(Project(p.root))
        mine = keys.own(p.submitter)["private"]
        os.chdir(HERE)
    N = f"Organum.Ponds_{b['maker']['tag']}."
    def f(name, about, expect, change=None, by=mine, tamper=None):
        x = copy.deepcopy(b)
        if change: change(x)
        z = share.pack(x, by)
        if tamper:
            k = share.Package(z)
            z = share.zipped({"entry.json": tamper(k.raw), "entry.sig": k.signature.encode()})
        case("file", name, about, {"zip": base64.b64encode(z).decode()}, {**expect, **({"entry": share.Package(z).digest} if expect is OK else {})})
    f("whole", "a file in the form that the rules describe, signed by its maker", OK)
    f("changed-afterwards", "a file that was changed after its maker signed it", NO, tamper=lambda raw: raw.replace(b"two evenings", b"ten evenings"))
    f("another-version", "a file that follows a version of the rules that doesn't exist", NO, lambda x: x.update(standard="999"))
    f("words-exchanged", "other words above the challenge than those that were certified", NO, lambda x: x["words"].update({N + "More": "find any number"}))
    f("limits-added", "limits that nobody certified", NO, lambda x: x["challenges"][N + "More"].update(limits={"people": [ONE], "sources": None}))
    f("record-fingerprint", "a record under the fingerprint of something else", NO, lambda x: x["records"][N + "counts"].update(fingerprint="0" * 64))
    f("record-left-out", "a record that the file doesn't list", NO, lambda x: x.update(records={}))
    m = {"record": N + "counts", "reason": "the sensor was broken", "who": b["maker"]["tag"], "day": "2026-12-29", "replacement": None}
    f("record-marked-wrong", "its maker says that a record is wrong", OK, lambda x: x["wrong"].update({N + "counts": m}))
    f("mark-without-a-reason", "a mark that doesn't say why counts too", OK, lambda x: x["wrong"].update({N + "counts": {**m, "reason": ""}}))
    f("mark-by-somebody-else", "a mark in somebody else's name", NO, lambda x: x["wrong"].update({N + "counts": {**m, "who": ONE}}))
    f("not-declared", "its maker doesn't say that they may share it", NO, lambda x: x["declared"].update(mayShare=False))


if __name__ == "__main__":
    find_lean()
    for old in HERE.glob("*/*.json"): old.unlink()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        os.environ["ORGANUM_ME"] = str(Path(d) / "me.toml")
        facts(); the_keys(); answers(); fingerprints(); files()
