open Lean Meta Elab Tactic in
/-- Put where `decide` failed: works out by running the statement, not by proof, whether it is false and what its sides are. -/
elab "organum_why" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let run (e : Expr) : MetaM String := unsafe evalExpr String (mkConst ``String) e
  let value (e : Expr) : MetaM (Option String) := do
    try return some (← run (← mkAppM ``toString #[e]))
    catch _ => try return some (← run (← mkAppM ``Std.Format.pretty #[← mkAppM ``repr #[e]])) catch _ => return none
  let truth ← try value (← mkAppOptM ``Decidable.decide #[some goal, none]) catch _ => pure none
  let core := goal.not?.getD goal
  let mut sides : Array Json := #[]
  if [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].any core.isAppOf then
    for e in [core.appFn!.appArg!, core.appArg!] do
      let shown := toString (← ppExpr e)
      if let some v ← value e then
        if v != shown then sides := sides.push (Json.arr #[shown, v])
  let answer := Json.mkObj [("says", toString (← ppExpr goal)), ("truth", toJson truth), ("sides", Json.arr sides)]
  logInfo m!"ORGANUM_WHY {answer.compress}"
  admitGoal (← getMainGoal)
