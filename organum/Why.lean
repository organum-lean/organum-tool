open Lean Meta in
/-- What a statement says, whether it is true or false when run (not by proof), and what its sides are. -/
def organumWhy (goal : Expr) : MetaM Json := do
  let run (e : Expr) : MetaM String := unsafe evalExpr String (mkConst ``String) e
  let value (e : Expr) : MetaM (Option String) := do
    try return some (← run (← mkAppM ``toString #[e]))
    catch _ => try return some (← run (← mkAppM ``Std.Format.pretty #[← mkAppM ``repr #[e]])) catch _ => return none
  -- a statement under a name of its own can be run once the name is opened
  let mut truth : Option String := none
  let mut open_ := goal
  for _ in [0:8] do
    truth ← try value (← mkAppOptM ``Decidable.decide #[some open_, none]) catch _ => pure none
    if truth.isSome then break
    let some e ← unfoldDefinition? open_ | break
    open_ := e.headBeta
  -- what can't be run, such as another person's recursive function, the kernel can still compute
  if truth.isNone then
    truth ← try
      match Kernel.whnf (← getEnv) {} (← mkAppOptM ``Decidable.decide #[some goal, none]) with
      | .ok (.const ``Bool.true _) => pure (some "true")
      | .ok (.const ``Bool.false _) => pure (some "false")
      | _ => pure none
    catch _ => pure none
  -- of several conditions, the first that is false says why
  let mut part := open_
  if truth == some "false" then
    for _ in [0:64] do
      let some (a, b) := part.and? | break
      let holds ← try value (← mkAppOptM ``Decidable.decide #[some a, none]) catch _ => pure none
      part := if holds == some "false" then a else b
  let several := open_.and?.isSome && truth == some "false"
  let core := if several then part.not?.getD part else goal.not?.getD goal
  let mut sides : Array Json := #[]
  if [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].any core.isAppOf then
    for e in [core.appFn!.appArg!, core.appArg!] do
      let shown := toString (← ppExpr e)
      if let some v ← value e then
        if v != shown then sides := sides.push (Json.arr #[shown, v])
  let mut says := toString (← ppExpr goal)
  if several then says := says ++ ", where this is false: " ++ toString (← ppExpr part)
  return Json.mkObj [("says", says), ("truth", toJson truth), ("sides", Json.arr sides)]

open Lean Meta Elab Tactic in
/-- Put where `decide` failed: reports what `organumWhy` finds. -/
elab "organum_why" : tactic => withMainContext do
  let answer ← organumWhy (← instantiateMVars (← getMainTarget))
  logInfo m!"ORGANUM_WHY {answer.compress}"
  admitGoal (← getMainGoal)
