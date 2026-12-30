import Organum.Core

/-! How the work was done, as rules that Lean checks on the log of a closed project. The software writes the log, and Lean trusts it for that. -/

namespace Organum.PROJECT

/-- one line of the log: its number, who did it, what was done, to what, for which challenge, and the marks of the line before and of itself. -/
structure Step where
  n      : Nat
  who    : String
  did    : String
  what   : String
  about  : String
  before : String
  mark   : String
  deriving Repr, DecidableEq

/-- a rule says whether a step may happen, given all the steps before it. -/
abbrev Rule := List Step → Step → Bool

/-- the rule holds at every step of the log. -/
def Always (rule : Rule) (log : List Step) : Prop := ∀ i, (h : i < log.length) → rule (log.take i) log[i] = true

/-- the rule forbids something: it is broken in this made-up log. -/
def Refuses (rule : Rule) (bad : List Step) : Prop := ¬ Always rule bad

/-- no line is missing or out of its place: each has the next number and names the mark of the line before it. -/
def nothingMissing : Rule := fun before s => s.n == before.length + 1 && s.before == ((before.getLast?.map (·.mark)).getD "start")

/-- the values of a table are shown only after a person certified a challenge about that table. -/
def valuesAfterCertifying : Rule := fun before s =>
  s.did != "values" || before.any (fun e => e.did == "opens" && e.what == s.what && before.any (fun c => c.who == "person" && c.did == "certified" && c.what == e.about))

/-- a person certified these rules before any value was shown, and they weren't certified anew afterwards. -/
def rulesComeFirst (rules : String) : Rule := fun before s =>
  (s.did != "values" || before.any (fun c => c.who == "person" && c.did == "certified" && c.what == rules)) &&
  (!(s.did == "certified" && s.what == rules) || !before.any (·.did == "values"))

/-- a program runs on real data only after it passed its cases, exactly as it is. A changed program is another one. -/
def testedBeforeReal : Rule := fun before s =>
  s.did != "real run" || before.any fun e => e.who == "software" && e.did == "tested" && e.what == s.what && e.about == s.about

/-- after a finished run on real data, the program of that name isn't changed. -/
def sameAfterReal : Rule := fun before s =>
  s.did != "program" || !before.any fun e => e.did == "finished" && e.about == s.about && e.what != s.what

/-- a file that the AI looked into to write its program isn't part of a real run, neither before nor after. -/
def samplesStayOut : Rule := fun before s =>
  (s.did != "used" || !before.any fun e => e.did == "sample" && e.what == s.what) && (s.did != "sample" || !before.any fun e => e.did == "used" && e.what == s.what)

/-- each name once. -/
def once (l : List String) : List String := l.foldl (fun seen x => bif seen.contains x then seen else seen ++ [x]) []

/-- every challenge that a person certified, also those without an answer. -/
def certifiedIn (log : List Step) : List String := once ((log.filter (·.did == "certified")).map (·.what))

/-- the challenges certified when values of their own table had already been shown. -/
def lateIn (log : List Step) : List String := once ((log.zipIdx.filter fun (s, i) =>
  s.did == "opens" && (log.take i).any fun e => e.did == "values" && e.what == s.what).map (·.1.about))

/-- how often an answer to it was handed in, and how often one was accepted. -/
def triesIn (log : List Step) (challenge : String) : Nat × Nat :=
  ((log.filter fun s => s.did == "answer" && s.what == challenge).length, (log.filter fun s => s.did == "accepted" && s.what == challenge).length)

/-- every program that the AI wrote: its versions, its runs on real data, and how many of them finished. -/
def programsIn (log : List Step) : List (String × Nat × Nat × Nat) :=
  let count (name did : String) := (log.filter fun s => s.did == did && s.about == name).length
  (once ((log.filter (·.did == "program")).map (·.about))).map fun p => (p, count p "program", count p "real run", count p "finished")

/-- what a reader is told about the work. -/
structure Work where
  steps     : Nat
  questions : List (String × Nat × Nat)
  late      : List String
  programs  : List (String × Nat × Nat × Nat)
  cannot    : List String
  lastMark  : String
  deriving Repr, DecidableEq

/-- the log keeps the six rules above, and `work` tells the truth about it: the number of steps, each certified challenge with its tries and how many were
accepted, the challenges certified too late, the AI's programs, what it said can't be done, and the last mark. -/
def KeptRules (rules : String) (log : List Step) (work : Work) : Prop :=
  Always nothingMissing log ∧ Always valuesAfterCertifying log ∧ Always (rulesComeFirst rules) log ∧
  Always testedBeforeReal log ∧ Always sameAfterReal log ∧ Always samplesStayOut log ∧
  work = ⟨log.length, (certifiedIn log).map (fun c => (c, triesIn log c)), lateIn log, programsIn log,
    (log.filter (·.did == "cannot")).map (·.what), (log.getLast?.map (·.mark)).getD ""⟩

instance (rule : Rule) (log : List Step) : Decidable (Always rule log) := by unfold Always; infer_instance
instance (rule : Rule) (log : List Step) : Decidable (Refuses rule log) := by unfold Refuses; infer_instance
instance (rules : String) (log : List Step) (work : Work) : Decidable (KeptRules rules log work) := by unfold KeptRules; infer_instance

/-! Each rule refuses a made-up log. -/

example : Refuses nothingMissing [⟨1, "AI", "read", "a", "", "start", "m1"⟩, ⟨3, "AI", "read", "b", "", "m2", "m3"⟩] := by decide +kernel
example : Refuses valuesAfterCertifying [⟨1, "AI", "values", "t", "", "start", "m1"⟩, ⟨2, "person", "certified", "Q", "", "m1", "m2"⟩, ⟨3, "person", "opens", "t", "Q", "m2", "m3"⟩] := by
  decide +kernel
example : Refuses valuesAfterCertifying [⟨1, "AI", "certified", "Q", "", "start", "m1"⟩, ⟨2, "AI", "opens", "t", "Q", "m1", "m2"⟩, ⟨3, "AI", "values", "t", "", "m2", "m3"⟩] := by
  decide +kernel
example : Refuses (rulesComeFirst "R") [⟨1, "AI", "values", "t", "", "start", "m1"⟩, ⟨2, "person", "certified", "R", "", "m1", "m2"⟩] := by decide +kernel

example : Refuses testedBeforeReal [⟨1, "software", "tested", "v1", "p", "", ""⟩, ⟨2, "software", "real run", "v2", "p", "", ""⟩] := by decide +kernel
example : Refuses sameAfterReal [⟨1, "software", "finished", "v1", "p", "", ""⟩, ⟨2, "AI", "program", "v2", "p", "", ""⟩] := by decide +kernel
example : Refuses samplesStayOut [⟨1, "AI", "sample", "f", "", "", ""⟩, ⟨2, "software", "used", "f", "p", "", ""⟩] := by decide +kernel

/-- HOW THE WORK WAS DONE. In the log of this project no step is missing, no table's values were shown before a person certified a challenge about it, and a person
certified these rules before any value was shown. Every program that the AI wrote passed its cases before it ran on real data, and didn't change after a finished run.
`work` lists every certified challenge with its tries, those certified too late, the programs, and what the AI said can't be done.
It rests on the software that wrote the log. It says nothing about what an AI remembers, or about what the pages it opened said. -/
def HowIWorked (log : List Step) (work : Work) : Prop := KeptRules "HowIWorked" log work

end Organum.PROJECT
