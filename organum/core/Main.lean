import Organum.Platform
import Shown
import Lean.Data.Json
open Lean Organum Organum.Platform

/-! The program. It decides nothing itself: it reads a saved log and one question from standard
input, asks `Platform`, and prints the answer.

Input: `{"log": [step, ...], "do": step}` or `{"log": [step, ...]}`.
Output: `{"error": why}`, or the log's reading: `published`, `retracted`, `flagged`, `length`,
and `lean`, the public steps written as Lean. With `"shown": [found, ...]` or `"asked": [[ai or null, same], ...]` in the
question, also what a reader is told about each, in `shown` and `asked`: a name, the words, and whether it holds. -/

deriving instance ToJson, FromJson for Action
deriving instance ToJson, FromJson for Step
deriving instance ToJson, FromJson for Verdict
deriving instance ToJson, FromJson for Found
deriving instance ToJson, FromJson for Shown
deriving instance ToJson, FromJson for Asked

def answer (input : String) : Except String Json := do
  let j ← Json.parse input
  let steps : Array Step ← j.getObjValAs? _ "log"
  let mut l ← (replay steps.toList).mapError ("the saved log is not one this platform could have made: " ++ ·)
  if let .ok a := j.getObjVal? "do" then l ← step l (← fromJson? a)
  let found := (j.getObjValAs? (Array Found) "shown").toOption.getD #[]
  let certified := (j.getObjValAs? (Array (Option Bool × Bool)) "asked").toOption.getD #[]
  return Json.mkObj [("shown", toJson (found.map fun f => let s := shown (retracted l) f; Json.arr #[toJson s, s.words, s.holds])),
    ("asked", toJson (certified.map fun (ai, same) => let a := asked ai same; Json.arr #[toJson a, a.words, decide (a = Asked.person)])),
    ("published", toJson (published l)), ("retracted", toJson (retracted l)),
    ("flagged", toJson (flagged l)), ("length", toJson l.length),
    ("lean", toJson ((repr (publicSteps l)).pretty 100))]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  match answer input with
  | .ok j => IO.println j.compress
  | .error e => IO.println (Json.mkObj [("error", toJson e)]).compress
