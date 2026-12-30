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

/-- what a reader is told about the work. -/
structure Work where
  steps     : Nat
  questions : List (String × Nat × Nat)
  late      : List String
  lastMark  : String
  deriving Repr, DecidableEq

/-- the log keeps the three rules above, and `work` tells the truth about it: the number of steps, each certified challenge with its tries and how many were
accepted, the challenges certified too late, and the last mark. -/
def KeptRules (rules : String) (log : List Step) (work : Work) : Prop :=
  Always nothingMissing log ∧ Always valuesAfterCertifying log ∧ Always (rulesComeFirst rules) log ∧
  work = ⟨log.length, (certifiedIn log).map (fun c => (c, triesIn log c)), lateIn log, (log.getLast?.map (·.mark)).getD ""⟩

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

/-- HOW THE WORK WAS DONE. In the log of this project no step is missing, no table's values were shown before a person certified a challenge about it, and a person
certified these rules before any value was shown. `work` lists every certified challenge with its tries, and those certified too late.
It rests on the software that wrote the log. It says nothing about what an AI remembers, or about what the pages it opened said. -/
def HowIWorked (log : List Step) (work : Work) : Prop := KeptRules "HowIWorked" log work

end Organum.PROJECT
