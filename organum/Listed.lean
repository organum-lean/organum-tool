import Lean
open Lean Meta

/-! What a kept file holds, read from the kernel's data. Usage: `lake env lean --run Listed.lean Used.X NAMES`, where the file NAMES
has one name per line. Prints one JSON line per record there, whatever its name, and one per other name in NAMES: its `kind`, what it
`says` and, for one about definite things, the definition it `states`, such as a challenge it answers; `intake`, for a record. The last line is `certificates`: what every declaration there rests on. -/

partial def reach (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some ci := env.find? n | return
  if (env.getModuleIdxFor? n).any fun i => [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot then return
  modify (·.insert n)
  for m in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) do reach env m

/-- a text once computed, or nothing if it doesn't come down to one written out. -/
def text (e : Expr) : MetaM String := do
  match ← withTransparency .all (whnf e) with
  | .lit (.strVal s) => return s
  | _ => return ""

unsafe def main (args : List String) : IO Unit := do
  let [mod, file] := args | throw <| .userError "give a module and a file of names"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := (← IO.FS.lines file).map String.toName
  let env ← importModules #[{module := mod.toName}] {} (trustLevel := 1024) (loadExts := true)
  let some idx := env.getModuleIdx? mod.toName | throw <| .userError "no such module"
  let isRecord (ci : ConstantInfo) := ci.type.isAppOf `Organum.Record
  let act : MetaM Unit := do
    let mut certificates := #[]
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? n | continue
      let ((), seen) := (reach env n).run {}
      let rests := (seen.toList.filter fun m => (env.find? m).any isRecord).map toString
      certificates := certificates.push <| Json.mkObj [("axioms", toJson ((← collectAxioms n).toList.map toString)), ("records", toJson rests)]
      if !isRecord ci && !names.contains n then continue
      let kind := if isRecord ci then "record" else if ci matches .thmInfo _ then "claim" else "word"
      let mut more := [("name", toJson n.toString), ("kind", toJson kind)]
      if kind == "claim" then more := more ++ [("says", toJson (toString (← ppExpr ci.type))), ("records", toJson rests),
        ("states", toJson ((ci.type.getAppFn.constName?.map toString).getD ""))]
      if kind == "record" then
        let i ← mkAppM `Organum.Record.intake #[← mkConstWithLevelParams n]
        let part (f : Name) := do text (← mkAppM (`Organum.Intake ++ f) #[i])
        more := more ++ [("intake", Json.mkObj [("source", ← part `source), ("entered", ← part `entered), ("route", ← part `route), ("submitter", ← part `submitter)])]
      IO.println (Json.mkObj more).compress
    IO.println (Json.mkObj [("certificates", Json.arr (certificates.toList.eraseDups.toArray))]).compress
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  discard <| (act.run' {} {}).toIO ctx {env}
