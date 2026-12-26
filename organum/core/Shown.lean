/-!
# Shown

What a reader is told about a statement, whoever draws it: a panel, a page or a link in an AI's answer.
The words and the rule that picks them are here; what is found (did Lean accept it, are the files the
ones it read) comes from the tool. Not in Organum yet: proposed as part of `Organum.Platform`.
-/

namespace Organum.Platform

/-- what Lean says of a statement. -/
inductive Verdict where
  /-- its kernel accepts a proof of it. -/
  | proved
  /-- it is false. -/
  | refuted
  /-- it has no proof now, and nothing shows that it is false. -/
  | unproved
  /-- there is no such statement. -/
  | absent
  deriving Repr, DecidableEq

/-- what is found about a statement. -/
structure Found where
  verdict : Verdict
  /-- whether the files are still those that Lean read. -/
  current : Bool
  /-- the records it rests on. -/
  records : List String
  /-- whether it answers a challenge about results with results that were recorded. -/
  score : Bool
  /-- whether it has figures typed in and rests on no record. -/
  typed : Bool
  deriving Repr, DecidableEq

/-- what a reader is told. -/
inductive Shown where
  | proved
  | measured
  | typed
  | retracted
  | unproved
  | refuted
  | outOfDate
  | missing
  deriving Repr, DecidableEq

/-- what to tell about a statement, when these records were retracted. The first doubt that applies is told. -/
def shown (retracted : List String) (f : Found) : Shown :=
  if f.verdict = .absent then .missing
  else if f.current = false then .outOfDate
  else if f.verdict = .refuted then .refuted
  else if f.verdict = .unproved then .unproved
  else if f.records.any retracted.contains = true then .retracted
  else if f.score = true then .measured
  else if f.typed = true then .typed
  else .proved

/-- whether it may be shown with a check mark. -/
def Shown.holds : Shown → Bool
  | .proved | .measured | .typed => true
  | _ => false

/-- the same in words. -/
def Shown.words : Shown → String
  | .proved => "Proved"
  | .measured => "Measured: true of what was recorded, not proved for other cases"
  | .typed => "Proved, but its figures are typed in and rest on no record"
  | .retracted => "Rests on a record that was retracted"
  | .unproved => "Not proved now"
  | .refuted => "False now"
  | .outOfDate => "Not checked since the files changed"
  | .missing => "No such statement here"

/-- who said that a challenge asks for what was meant. -/
inductive Asked where
  | person
  | ai
  | changed
  | nobody
  deriving Repr, DecidableEq

/-- who said it, given whether an AI did (if anybody) and whether the challenge is still what they read. -/
def asked (byAI : Option Bool) (same : Bool) : Asked :=
  match byAI with
  | none => .nobody
  | some ai => if same = false then .changed else if ai = true then .ai else .person

/-- the same in words. -/
def Asked.words : Asked → String
  | .person => "Certified by a person"
  | .ai => "Certified by an AI, not a person"
  | .changed => "Changed since it was certified"
  | .nobody => "Not certified"

/-- a check mark means that Lean accepts a proof, that the files are the ones it read, and that no
    record it rests on was retracted. -/
theorem holds_means {rs : List String} {f : Found} (h : (shown rs f).holds = true) :
    f.verdict = .proved ∧ f.current = true ∧ ∀ r ∈ f.records, r ∉ rs := by
  have verdicts : f.verdict = .absent ∨ f.verdict = .refuted ∨ f.verdict = .unproved ∨ f.verdict = .proved := by
    cases f.verdict <;> simp
  have none (hn : ¬ f.records.any rs.contains = true) : ∀ r ∈ f.records, r ∉ rs :=
    fun r hr hx => hn (List.any_eq_true.mpr ⟨r, hr, List.contains_iff_mem.mpr hx⟩)
  unfold shown at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | simp_all

/-- a score on recorded results is never called proved. -/
theorem score_not_proved {rs : List String} {f : Found} (h : f.score = true) : shown rs f ≠ .proved := by
  unfold shown
  repeat' split
  all_goals first | decide | contradiction

/-- a name that doesn't exist is told as such, whatever else is said of it. -/
theorem absent_missing {rs : List String} {f : Found} (h : f.verdict = .absent) : shown rs f = .missing := by
  simp [shown, h]

/-- "certified by a person" is said only if one did and it hasn't changed since. -/
theorem person_means {byAI : Option Bool} {same : Bool} (h : asked byAI same = .person) :
    byAI = some false ∧ same = true := by
  cases byAI with
  | none => cases h
  | some ai => cases ai <;> cases same <;> first | exact ⟨rfl, rfl⟩ | cases h

end Organum.Platform
