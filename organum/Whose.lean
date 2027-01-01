/-! Follows `Behind.lean`. Whose records a declaration rests on, by whatever way it reaches them. Usage: `lake env lean --run Whose.lean Mod.A ... -- Name.a ...`.
Prints one JSON line per name: `lists`, for a definition that is a list of texts; `flag`, for one that is true or false; the `module` it is in; `records`, each with its `name`, the `module` it is in,
what it was made `from`, and the `submitter`, `route`, `source` and day (`entered`) it states, if they are written out; and `made`, what else on the way makes a record without being one. -/

/-- a text once computed, if it comes down to one written out. -/
def text? (e : Expr) : MetaM (Option String) := do
  match ← withTransparency .all (whnf e) with
  | .lit (.strVal s) => return some s
  | _ => return none

partial def texts? (e : Expr) : MetaM (Option (List String)) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let some s ← text? e.appFn!.appArg! | return none
    let some l ← texts? e.appArg! | return none
    return some (s :: l)
  return none

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  let env ← importModules ((mods.map ({module := ·.toName})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let act : MetaM Unit := do
    for s in names.drop 1 do
      let some ci := env.find? s.toName | continue
      let ((), seen) := (reach env s.toName).run {}
      let mut records : Array Json := #[]
      for m in seen.toList do
        let some mi := env.find? m | continue
        if isRecord env mi then
          let c ← mkConstWithLevelParams m
          let part (f : Name) := do text? (← mkAppM f #[← mkAppM `Organum.Record.intake #[c]])
          let mod := (env.getModuleIdxFor? m).map fun i => env.header.moduleNames[i.toNat]!.toString
          records := records.push <| Json.mkObj [("name", toJson m.toString), ("module", toJson mod),
            ("submitter", toJson (← part `Organum.Intake.submitter)), ("route", toJson (← part `Organum.Intake.route)),
            ("source", toJson (← part `Organum.Intake.source)), ("entered", toJson (← part `Organum.Intake.entered)), ("from", toJson (((mi.value? (allowOpaque := true)).map madeFrom |>.getD []).map toString))]
      let lists ← if ci.type.isAppOfArity ``List 1 && ci.type.appArg!.isConstOf ``String then texts? (mkConst s.toName) else pure none
      let flag ← if ci.type.isConstOf ``Bool then
          match ← withTransparency .all (whnf (mkConst s.toName)) with
          | .const ``true _ => pure (some true) | .const ``false _ => pure (some false) | _ => pure none
        else pure none
      let home := (env.getModuleIdxFor? s.toName).map fun i => env.header.moduleNames[i.toNat]!.toString
      IO.println (Json.mkObj [("name", toJson s), ("lists", toJson lists), ("flag", toJson flag), ("module", toJson home), ("records", Json.arr records), ("made", toJson ((makesRecord env seen.toList).map toString))]).compress
  discard <| (act.run' {} {}).toIO ctx {env}
