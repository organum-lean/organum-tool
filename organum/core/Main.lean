import Organum.Platform
import Organum.PlatformShown
import Organum.PlatformEntry
import Organum.PlatformTrust
import Organum.PlatformShared
import Lean.Data.Json
open Lean Organum Organum.Platform

/-! The program. It decides nothing itself: it reads a saved log and one question from standard
input, asks `Platform`, and prints the answer.

Input: `{"log": [step, ...], "do": step}` or `{"log": [step, ...]}`.
Output: `{"error": why}`, or the log's reading: `published`, `retracted`, `flagged`, `length`,
and `lean`, the public steps written as Lean. With `"shown": [found, ...]` or `"asked": [[ai or null, same], ...]` in the
question, also what a reader is told about each, in `shown` and `asked`: a name, the words, and whether it holds.
With `"drafts": [draft, ...]`, what the record of each says about how it came in, and why it may not be entered yet (or null).
With `"limits"`, `"ais"` and `"origins"`, in `refusals`, why an answer that these AIs helped to make and that rests on these records is refused.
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
deriving instance ToJson, FromJson for Certificate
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
  return Json.mkObj <| (← sharing j) ++ [("refusals", toJson refusals), ("drafts", toJson (drafts.map fun d => Json.arr #[d.told, toJson d.refusal])),
    ("shown", toJson (found.map fun f => let s := shown (retracted l ++ fallen) f; Json.arr #[toJson s, s.words, s.holds])),
    ("asked", toJson (certified.map fun (ai, same) => let a := asked ai same; Json.arr #[toJson a, a.words, decide (a = Asked.person)])),
    ("published", toJson (published l)), ("retracted", toJson (retracted l)),
    ("flagged", toJson (flagged l)), ("length", toJson l.length),
    ("lean", toJson ((repr (publicSteps l)).pretty 100))]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  match answer input with
  | .ok j => IO.println j.compress
  | .error e => IO.println (Json.mkObj [("error", toJson e)]).compress
