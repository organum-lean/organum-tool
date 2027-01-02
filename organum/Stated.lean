/-! Follows `Behind.lean`. What some theorems say, as Lean's kernel has it. Usage: `lake env lean --run Stated.lean Mod.A ... -- Theorem.a ...`. Prints one JSON line per
theorem: `says`, its whole statement; `states`, the definition it applies, such as a challenge; `definitions`, everything that the statement is made of, down to what comes
with Lean and to Organum's `Core`, each with its `name` and its `lean`; and `others`, the names that it uses from libraries that don't build on Organum, such as Mathlib.
What a record holds is left out: a record is only named. `records` are all records that the statement uses, also those that another
record was worked out or made from. -/

/-- the names that a statement is made of: through definitions, but not into what a record holds, into proofs, or into other libraries.
`holds` says to go into what a record holds too. -/
partial def madeOf (env : Environment) (inside : Name → Bool) (holds : Bool) (e : Expr) : StateM (Array Name) Unit := do
  for n in e.getUsedConstants do
    if (← get).contains n then continue
    modify (·.push n)
    let some ci := env.find? n | continue
    if !inside n then continue
    madeOf env inside holds ci.type
    unless !holds && isRecord env ci || ci matches .thmInfo _ do (ci.value?.forM (madeOf env inside holds))
    if let .inductInfo i := ci then for c in i.ctors do (env.find? c).forM fun k => madeOf env inside holds k.type

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  let env ← importModules ((mods.map ({module := ·.toName})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let mut on : Std.HashMap Name Bool := {}
  for m in env.header.moduleNames, d in env.header.moduleData do      -- a file comes after those that it imports
    on := on.insert m (m == `Organum.Core || d.imports.any fun i => on.getD i.module false)
  let there := on
  let home (n : Name) : Name := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
  let inside (n : Name) : Bool := there.getD (home n) true && home n != `Organum.Core
  -- everything is written out, however long it is: a statement that is cut short is another statement
  let opts : Options := ({} : Options) |>.set `pp.deepTerms true |>.set `pp.proofs true |>.set `pp.maxSteps (1000000 : Nat) |>.set `format.width (160 : Nat)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0, options := opts, currNamespace := .anonymous}
  let act : MetaM Unit := do
    for s in names.drop 1 do
      let some ci := env.find? s.toName | continue
      let ((), used) := (madeOf env inside false ci.type).run #[]
      let ((), all) := (madeOf env inside true ci.type).run #[]
      let mut defs := #[]
      for n in used do
        let some d := env.find? n | continue
        if !inside n || d matches .ctorInfo _ | .recInfo _ || (env.getProjectionFnInfo? n).isSome then continue
        let shown ← match d with
          | .inductInfo i =>
            -- what its own fields are called says what they mean
            let cs ← i.ctors.mapM fun c => do forallTelescope (← inferType (← mkConstWithLevelParams c)) fun xs r => do
              let fields ← (xs.toList.drop i.numParams).mapM fun x => do return s!"({(← x.fvarId!.getUserName)} : {← ppExpr (← inferType x)})"
              return s!"{c} {" ".intercalate fields} : {← ppExpr r}"
            pure s!"{← ppExpr d.type}\n{"\n".intercalate cs}"
          | _ => if isRecord env d then pure s!"{← ppExpr d.type}" else if d matches .thmInfo _ then pure s!"{← ppExpr d.type}" else
            match d.value? with | some v => pure s!"{← ppExpr d.type} :=\n{← ppExpr v}" | none => pure s!"{← ppExpr d.type}"
        defs := defs.push <| Json.mkObj [("name", n.toString), ("lean", shown), ("record", isRecord env d), ("module", (home n).toString)]
      let others := used.filter fun n => !there.getD (home n) true && ![`Init, `Std, `Lean].contains (home n).getRoot
      IO.println (Json.mkObj [("name", toJson s), ("says", toJson (toString (← ppExpr ci.type))), ("states", toJson ((ci.type.consumeMData.getAppFn.constName?.map toString).getD "")),
        ("definitions", Json.arr defs), ("records", toJson ((all.filter fun n => (env.find? n).any (isRecord env)).map toString)), ("others", toJson (others.map toString))]).compress
  discard <| (act.run' {} {}).toIO ctx {env}
