"""Asks the gate of a closed project (Gate.lean) before each step. Lean decides there, with rules that it proved no session can break; here its answer is only passed on.
If the gate can't be asked, or gives anything but its two answers, nothing happens."""

import contextlib
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from .project import find_lean

HERE = Path(__file__).parent
WHY = {
    "nothingMissing": "the log would miss a step",
    "valuesAfterCertifying": "values are shown only after a challenge about their table was certified",
    "rulesComeFirst": "before any value is shown a person has to certify the rules for the work (HowIWorked), and only then",
    "onlyIfLeft": "only a person certifies, unless they left that question to the AI",
    "allFixedFirst": "no value is shown until every question on the list is certified",
    "methodFirst": "a question is listed only after `method` was used for it",
    "testedBeforeReal": "a program runs on real data only after it passed its cases, exactly as it is",
    "sameAfterReal": "a program isn't changed after a finished run on real data",
    "samplesStayOut": "a file that was looked at as it is can't be real data, nor the other way round",
    "onePaperEach": "each worker has one paper, which the lead named, and nobody works without one except a checker",
    "leadOnlyDirects": "the lead does none of the work on a paper",
    "ownQuestions": "a question is planned and answered by workers of one paper",
    "treeByPapers": "each paper in the tree had a worker, and its questions were planned by its workers",
    "checkerIsFresh": "a checker does none of the work",
    "onlyCheckersCertify": "only a checker certifies for the AI",
    "objectionsHold": "a checker objected to it, and nothing was written anew since",
    "bottomUp": "a question is planned only after the papers it rests on have handed on their results",
    "looksFirst": "look at the definitions that are there, with `definitions`, before you write any",
}


class Refused(ValueError):
    """A rule forbids this step, so it doesn't happen."""


class Down(Exception):
    """The gate can't be asked, or doesn't take the log as it is. Then nothing can be done at all."""


def line_of(e):
    """One entry of the trace as Lean sees it, here and in the table that `finish` enters."""
    return [
        e["n"],
        e.get("who", "AI"),
        e["door"],
        " ".join(e["asked"].split())[:200].strip() or "-",
        e.get("about") or "-",
        e["before"][:16],
        e["mark"][:16],
    ]


class Gate:
    def __init__(self, folder, team):
        self.team, self.n, self.last = team, 0, None  # how much of the log it holds
        text = "\n".join(
            (HERE / f"{f}.lean").read_text(encoding="utf-8")
            for f in (
                ("Workflow", "Team", "Gate", "TeamGate")
                if team
                else ("Workflow", "Gate", "AloneGate")
            )
        )
        text = re.sub(r"(?m)^import .*\n", "", text).replace("PROJECT", "Gate")
        find_lean()
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
            f = Path(d) / "Gate.lean"
            f.write_text(text, encoding="utf-8", newline="\n")
            try:
                self.it = subprocess.Popen(
                    ["lean", "--run", str(f)],
                    cwd=folder,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL,
                )
            except OSError as e:
                raise Down(f"the gate can't start, so nothing can be done here: {e}")
            self.ask(
                "ask", {"n": 1, "door": "read", "asked": "", "before": "start", "mark": ""}
            )  # it answers only once Lean has checked its proofs

    def ask(self, how, e):
        """The name of the rule that forbids this step, or None."""
        try:
            self.it.stdin.write(
                ("\t".join([how, *map(str, line_of(e))]) + "\n").encode("utf-8", "replace")
            )
            self.it.stdin.flush()
            said = self.it.stdout.readline().decode("utf-8", "replace").strip()
        except OSError as x:
            said = repr(x)
        if said == "yes":
            return None
        if m := re.fullmatch(r"no (\w+)", said):
            if m[1] in WHY:
                return m[1]
        self.close()
        raise Down(
            f"the gate gives no answer, so nothing can be done here: {said[:300] or 'it stopped'}"
        )

    def close(self):
        self.it.kill()
        self.it.wait()
        for f in (self.it.stdin, self.it.stdout):
            with contextlib.suppress(OSError):
                f.close()


GATE = None


def forget():
    global GATE
    if GATE:
        GATE.close()
    GATE = None


def current(folder, steps, unfit, team=False):
    """The gate, holding exactly these steps. Other programs write to the log too, such as the hook, so it may have to catch up."""
    global GATE
    if GATE and (
        GATE.team != team
        or GATE.it.poll() is not None
        or GATE.n > len(steps)
        or GATE.n
        and steps[GATE.n - 1]["mark"] != GATE.last
    ):
        forget()
    if not GATE:
        if why := unfit():
            raise Down(f"{why}, so nothing more can be done in this project")
        GATE = Gate(folder, team)
    for e in steps[GATE.n :]:
        if no := GATE.ask("add", e):
            forget()
            raise Down(
                f"step {e['n']} of the log broke a rule: {WHY[no]}. So nothing more can be done in this project. If an older version of organum began it, go on with that version, or begin a new project"
            )
        GATE.n, GATE.last = e["n"], e["mark"]
    return GATE


@contextlib.contextmanager
def alone(folder):
    """One writer at a time, so that nothing comes between the gate's answer and the line in the log. The system frees it if a program dies."""
    f = Path(folder) / ".organum" / "log-lock"
    f.parent.mkdir(exist_ok=True)
    with f.open("a+b") as h:
        if os.name == "nt":
            import msvcrt

            h.seek(0)
            while True:
                try:
                    msvcrt.locking(h.fileno(), msvcrt.LK_NBLCK, 1)
                    break
                except OSError:
                    time.sleep(0.05)
        else:
            import fcntl

            fcntl.flock(h, fcntl.LOCK_EX)
        try:
            yield
        finally:
            if os.name == "nt":
                h.seek(0)
                msvcrt.locking(h.fileno(), msvcrt.LK_UNLCK, 1)
