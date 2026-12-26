/-!
# Entry

What is said about data before it becomes a record, and when it may become one. Every way in (a file, an
address, a table typed by hand, a paper that an AI read) ends here. The tool brings the facts; what must be
known and what a reader is told are decided here. Not in Organum yet: proposed as part of `Organum.Platform`.
-/

namespace Organum.Platform

/-- who looked at the data before it was entered. -/
inductive Looked where
  | person (name : String)
  | nobody
  deriving Repr, DecidableEq

/-- data that somebody wants to enter. -/
structure Draft where
  /-- what it came from: a program, an instrument, a person or a paper, and which. -/
  source : String
  /-- the address it was fetched from and the day, if it was. -/
  fetched : Option (String × String)
  /-- the AI that read it out of the original, if one did. -/
  reader : Option String
  /-- whether the project holds the original. -/
  original : Bool
  /-- who looked at it; nothing if nobody was asked yet. -/
  looked : Option Looked
  deriving Repr, DecidableEq

/-- how a reader is told that an AI read it. -/
def readBy (ai : String) : String := " Read from the original by an AI: " ++ ai ++ "."

/-- how a reader is told where it was fetched. -/
def fetchedFrom (a : String × String) : String := " Fetched from " ++ a.1 ++ " on " ++ a.2 ++ "."

/-- how a reader is told that nobody looked. -/
def notLooked : String := " Nobody looked at it before it was entered."

/-- what the record says about how it came in, after its source. -/
def Draft.told (d : Draft) : String :=
  (d.fetched.map fetchedFrom).getD "" ++ (d.reader.map readBy).getD "" ++
    (if d.looked = some .nobody then notLooked else "")

/-- why it may not be entered yet, if it may not. -/
def Draft.refusal (d : Draft) : Option String :=
  if d.source.isEmpty = true then some "say what it came from"
  else if (d.fetched.isSome || d.reader.isSome) = true ∧ d.original = false then some "the original is not in the project"
  else match d.looked with
    | none => some "nobody has looked at it yet"
    | some (.person n) => if n.isEmpty = true then some "say who looked at it" else none
    | some .nobody => none

/-- what is entered has a source, somebody was asked to look, and an original is kept of what was fetched or read. -/
theorem entered_means {d : Draft} (h : d.refusal = none) :
    d.source.isEmpty = false ∧ d.looked ≠ none ∧ ((d.fetched ≠ none ∨ d.reader ≠ none) → d.original = true) := by
  unfold Draft.refusal at h
  split at h
  · simp at h
  · rename_i a
    split at h
    · simp at h
    · rename_i b
      refine ⟨by simpa using a, fun l => by simp [l] at h, fun k => ?_⟩
      have : (d.fetched.isSome || d.reader.isSome) = true := by
        rcases k with k | k <;> simp [Option.isSome_iff_ne_none, k]
      cases o : d.original
      · exact absurd ⟨this, o⟩ b
      · rfl

/-- a record that an AI read says so, and names the AI. -/
theorem reader_told {d : Draft} {ai : String} (h : d.reader = some ai) :
    ∃ a b, d.told = a ++ readBy ai ++ b :=
  ⟨(d.fetched.map fetchedFrom).getD "", if d.looked = some .nobody then notLooked else "", by simp [Draft.told, h]⟩

/-- a record that nobody looked at says so. -/
theorem unlooked_told {d : Draft} (h : d.looked = some .nobody) : ∃ a, d.told = a ++ notLooked :=
  ⟨(d.fetched.map fetchedFrom).getD "" ++ (d.reader.map readBy).getD "", by simp [Draft.told, h]⟩

end Organum.Platform
