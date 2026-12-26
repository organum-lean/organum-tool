/-!
# Trust

Whose records an answer may rest on. Nobody decides that for everybody: whoever asks says it in the challenge that they
certify, and an answer that rests on any other record is refused. The tool finds the records an answer rests on, who entered
each and where it was fetched; what is accepted is decided here. Not in Organum yet: proposed as part of `Organum.Platform`.
-/

namespace Organum.Platform

/-- what is known of one record behind an answer. -/
structure Origin where
  /-- its name. -/
  record : String
  /-- the tag of who entered it, a place and an account there, such as `github:110793315`; nothing if that was not checked. -/
  who : Option String
  /-- the public source it was fetched from, such as `clinicaltrials.gov`; nothing if it was not. -/
  source : Option String
  deriving Repr, DecidableEq

/-- what a challenge allows: a list, or nothing if it doesn't say. -/
structure Limits where
  /-- the tags of the people whose records may be used. -/
  people : Option (List String)
  /-- the public sources that records may be fetched from. -/
  sources : Option (List String)
  deriving Repr, DecidableEq

/-- why a value is not on a list, if there is a list and it is not. -/
def off (unknown : String) (other : String → String) : Option (List String) → Option String → Option String
  | none, _ => none
  | some _, none => some unknown
  | some l, some x => if x ∈ l then none else some (other x)

/-- why a record may not be used, if it may not. -/
def Limits.refusal (l : Limits) (o : Origin) : Option String :=
  (off s!"it rests on {o.record}, and nothing shows who entered that" (fun w => s!"it rests on {o.record}, entered by {w}, whose records the challenge doesn't allow") l.people o.who).or
    (off s!"it rests on {o.record}, which was not fetched from a public source" (fun s => s!"it rests on {o.record}, fetched from {s}, which the challenge doesn't allow") l.sources o.source)

/-- every reason to refuse an answer that rests on these records. -/
def Limits.refusals (l : Limits) (os : List Origin) : List String := os.filterMap l.refusal

/-- nothing is wrong with a value only if there is no list or it is on it. -/
theorem off_none {u : String} {f : String → String} {l : Option (List String)} {x : Option String} (h : off u f l x = none) :
    ∀ ps, l = some ps → ∃ w ∈ ps, x = some w := by
  intro ps hl
  subst hl
  cases x with
  | none => simp [off] at h
  | some w => exact ⟨w, by simpa [off] using h, rfl⟩

/-- an accepted answer rests only on records of the people, and from the sources, that the challenge allows. -/
theorem accepted_means {l : Limits} {os : List Origin} (h : l.refusals os = []) : ∀ o ∈ os,
    (∀ ps, l.people = some ps → ∃ w ∈ ps, o.who = some w) ∧ (∀ ss, l.sources = some ss → ∃ s ∈ ss, o.source = some s) := by
  intro o ho
  have h := List.filterMap_eq_nil_iff.mp h o ho
  rw [Limits.refusal, Option.or_eq_none_iff] at h
  exact ⟨off_none h.1, off_none h.2⟩

/-- a challenge that says nothing about whose records refuses none. -/
theorem no_limits (os : List Origin) : (Limits.mk none none).refusals os = [] := by
  simp [Limits.refusals, Limits.refusal, off]

end Organum.Platform
