import Organum.Platform
import Organum.PlatformShown
import Organum.PlatformEntry
import Organum.PlatformTrust
import Organum.PlatformShared
import Organum.PlatformVerdict
import Organum.Standard
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
open Lean Organum Organum.Platform Organum.Standard

/-! The program. It decides nothing itself: it reads a saved log and one question from standard
input, asks `Platform`, and prints the answer.

Input: `{"log": [step, ...], "do": step}` or `{"log": [step, ...]}`.
Output: `{"error": why}`, or the log's reading: `published`, `retracted`, `flagged`, `length`,
and `lean`, the public steps written as Lean. With `"shown": [found, ...]` or `"asked": [[ai or null, same], ...]` in the
question, also what a reader is told about each, in `shown` and `asked`: a name, the words, and whether it holds.
With `"drafts": [draft, ...]`, what the record of each says about how it came in, and why it may not be entered yet (or null).
With `"limits"`, `"ais"` and `"origins"`, in `refusals`, why an answer that these AIs helped to make and that rests on these records is refused.
With `"answer"`, in `unaccepted`, why it is not accepted; with `"run"`, in `unrun`, why that run may not be entered, and in `unknowns` what isn't known of it; with `"mark"`, in `unmarked`, why that mark may not
be made; with `"marks"`, in `wrong`, the records that count as wrong and in `objections` what others say; with `"intakes"`, in `incomplete`, which of them leave something
blank; with `"routes"`, in `ran`, which of these ways in are a program's; with `"keys"`, in `counting`, which of these signatures count as their maker's.
With `"judge"`, in `outcome`, what may be said of a theorem: whether it is `refused`, `proved` or `accepted`, `why` it isn't more, and which certifications stand. That
comes from everything `behind` it, as Proof.lean read it, and what is `known`.
With `"publication"`, why it may not be published; with `"policy"` and `"offers"`, for each, why nobody may use it and why this person may not.
With `"library"`, the records in `"rests"` that no longer stand, those whose source is gone, and the library after the removals in `"removals"`, or why one is refused.
Every `shown` counts the records in `"fallen"` as gone too. -/

deriving instance ToJson, FromJson for Action
deriving instance ToJson, FromJson for Step
deriving instance ToJson, FromJson for Verdict
deriving instance ToJson, FromJson for Found
deriving instance ToJson, FromJson for Shown
deriving instance ToJson, FromJson for Asked
deriving instance ToJson, FromJson for Looked
deriving instance ToJson, FromJson for Draft
deriving instance ToJson, FromJson for Origin
deriving instance ToJson, FromJson for Limits
deriving instance ToJson, FromJson for Certification
deriving instance ToJson, FromJson for Certificate
deriving instance ToJson, FromJson for Retraction
deriving instance ToJson, FromJson for Mark
deriving instance ToJson, FromJson for Input
deriving instance ToJson, FromJson for Run
deriving instance ToJson, FromJson for Standard.Answer
deriving instance ToJson, FromJson for Key
deriving instance ToJson, FromJson for Intake
deriving instance ToJson, FromJson for Declared
deriving instance ToJson, FromJson for Publication
deriving instance ToJson, FromJson for Attestation
deriving instance ToJson, FromJson for Offer
deriving instance ToJson, FromJson for Policy
deriving instance ToJson, FromJson for Item
deriving instance ToJson, FromJson for Ground
deriving instance ToJson, FromJson for Removal
deriving instance ToJson, FromJson for Notice
deriving instance ToJson, FromJson for Library

deriving instance ToJson, FromJson for Certified
deriving instance ToJson, FromJson for Comparison
deriving instance ToJson, FromJson for Known

/-- one thing behind a proof, as it was read from the compiled files. -/
structure Behind where
  name : String
  uses : List String
  isAxiom : Bool
  isRecord : Bool
  deriving ToJson, FromJson

/-- the last decision about a result. `proved_means` and `accepted_outcome_means` hold of it, since it is `outcome` of what was read. Something that is
    used and isn't in the list was not found, so nothing is proved then. -/
structure Judge where
  «theorem» : String
  behind : List Behind
  known : Known
  deriving FromJson

def Judge.answer (d : Judge) : Outcome :=
  let table := Std.HashMap.ofList (d.behind.map fun b => (b.name, b))
  let names := Std.HashSet.ofList (d.behind.map (·.name))
  outcome { uses := fun n => (table[n]?.map (·.uses)).getD [], isAxiom := fun n => table[n]?.any (·.isAxiom), isRecord := fun n => table[n]?.any (·.isRecord), name := id }
    d.theorem { all := names.toList, has := names.contains, honest := fun _ h => by simpa using h } d.known

/-- something signed at `time` by the last of the keys `offered`, and the lists of keys that are known for that maker. -/
structure Signing where
  known : List (List Key)
  offered : List Key
  time : String
  deriving FromJson

/-- the same, for other programs to read. -/
def read : Outcome → Json
  | .refused why => Json.mkObj [("verdict", "refused"), ("why", why), ("certified", toJson ([] : List String))]
  | .proved why => Json.mkObj [("verdict", "proved"), ("why", why), ("certified", toJson ([] : List String))]
  | .accepted cs => Json.mkObj [("verdict", "accepted"), ("why", Json.null), ("certified", toJson (cs.map (·.id)))]

/-- one removal, with who asks for it and when. -/
structure Taking where
  who : String
  time : String
  name : String
  how : Removal
  deriving ToJson, FromJson

/-- what is asked under this name, if it is. -/
def given [FromJson α] (j : Json) (name : String) : Except String (Option α) :=
  match j.getObjVal? name with
  | .ok v => some <$> fromJson? v
  | .error _ => pure none

/-- the answers that hold for every program. -/
def general (j : Json) : Except String (List (String × Json)) := do
  let mut out := []
  if let some a ← given (α := Standard.Answer) j "answer" then out := out ++ [("unaccepted", toJson (a.refusal leansAxioms))]
  if let some d ← given (α := Judge) j "judge" then out := out ++ [("outcome", read d.answer)]
  if let some r ← given (α := Run) j "run" then out := out ++ [("unrun", toJson r.refusal), ("unknowns", toJson (unknownsOf r))]
  if let some r ← given (α := Retraction) j "mark" then out := out ++ [("unmarked", toJson (refusalToMark r))]
  if let some l ← given (α := List Mark) j "marks" then out := out ++ [("wrong", toJson (Standard.fallen l)), ("objections", toJson (objections l))]
  if let some l ← given (α := List Intake) j "intakes" then out := out ++ [("incomplete", toJson (l.map (!complete ·)))]
  if let some l ← given (α := List Signing) j "keys" then out := out ++ [("counting", toJson (l.map fun s => countsAs s.known s.offered s.time))]
  if let some l ← given (α := List String) j "routes" then out := out ++ [("ran", toJson (l.map fun r => ran ⟨"", "", r, ""⟩))]
  return out

/-- the answers about shared work. -/
def sharing (j : Json) : Except String (List (String × Json)) := do
  let mut out := []
  if let some c ← given (α := Publication) j "publication" then out := out ++ [("unpublished", toJson c.refusal)]
  if let some p ← given (α := Policy) j "policy" then
    let offers ← j.getObjValAs? (Array Offer) "offers"
    out := out ++ [("unused", toJson (offers.map fun o => #[toJson (p.doubt o), toJson (p.refusal o)]))]
  if let some l ← given (α := Library) j "library" then
    let removals := (← given (α := Array Taking) j "removals").getD #[]
    let l ← removals.toList.foldlM (fun l t => l.remove t.who t.time t.name t.how) l
    let rests := (← given j "rests").getD []
    out := out ++ [("library", toJson l), ("fallen", toJson (l.fallen rests)), ("gone", toJson (l.goneFrom rests))]
  return out

def answer (input : String) : Except String Json := do
  let j ← Json.parse input
  let steps : Array Step ← j.getObjValAs? _ "log"
  let mut l ← (replay steps.toList).mapError ("the saved log is not one this platform could have made: " ++ ·)
  if let .ok a := j.getObjVal? "do" then l ← step l (← fromJson? a)
  let found := (j.getObjValAs? (Array Found) "shown").toOption.getD #[]
  let certified := (j.getObjValAs? (Array (Option Bool × Bool)) "asked").toOption.getD #[]
  let drafts ← match j.getObjVal? "drafts" with
    | .ok d => fromJson? (α := Array Draft) d
    | .error _ => pure #[]
  let refusals ← match j.getObjVal? "limits" with
    | .ok given => do
      let limits ← fromJson? (α := Limits) given
      let origins ← j.getObjValAs? (Array Origin) "origins"
      pure (limits.refusals (← j.getObjValAs? (List String) "ais") origins.toList)
    | .error _ => pure []
  let fallen := (j.getObjValAs? (List String) "fallen").toOption.getD []
  return Json.mkObj <| (← general j) ++ (← sharing j) ++ [("refusals", toJson refusals), ("drafts", toJson (drafts.map fun d => Json.arr #[d.told, toJson d.refusal])),
    ("shown", toJson (found.map fun f => let s := shown (retracted l ++ fallen) f; Json.arr #[toJson s, told (retracted l ++ fallen) f, s.holds])),
    ("asked", toJson (certified.map fun (ai, same) => let a := asked ai same; Json.arr #[toJson a, a.words, decide (a = Asked.person)])),
    ("published", toJson (published l)), ("retracted", toJson (retracted l)),
    ("flagged", toJson (flagged l)), ("length", toJson l.length),
    ("lean", toJson ((repr (publicSteps l)).pretty 100))]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  match answer input with
  | .ok j => IO.println j.compress
  | .error e => IO.println (Json.mkObj [("error", toJson e)]).compress
