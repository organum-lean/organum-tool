import Lean
open Lean Meta

/-! The types that definitions take and give, so that the tool can make inputs for them.
Usage: `lake env lean --run Types.lean Mod.A Mod.B ... -- Name.a Name.b ...`; prints one JSON line per
definition: its `name`, and `args` and `result` where data of those types can be written out.
What the files declare, and what each claim rests on, comes from Organum's own `scripts/Entries.lean`. -/

/-- a type as a tree of the shapes whose values can be written out and read back. -/
partial def shape (depth : Nat) (e : Expr) : MetaM Json := do
  let other := do return Json.mkObj [("t", "?"), ("show", toString (← ppExpr e))]
  if depth == 0 then return ← other
  let e ← whnfR e
  let node (t : String) (xs : Array Expr) := do
    return Json.mkObj [("t", t), ("of", toJson (← xs.mapM (shape (depth - 1))))]
  if e.isProp then return Json.mkObj [("t", "Prop")]
  match e.getAppFn, e.getAppArgs with
  | .const n _, args =>
    if args.isEmpty && #[`Nat, `Int, `Rat, `Bool, `String].contains n then
      return Json.mkObj [("t", n.toString)]
    if #[`List, `Array, `Option, `Prod].contains n then return ← node n.toString args
    let env ← getEnv
    if let some info := getStructureInfo? env n then
      let some (.inductInfo ind) := env.find? n | return ← other
      let some (.ctorInfo c) := env.find? ind.ctors.head! | return ← other
      let t ← instantiateForall (← instantiateTypeLevelParams c.toConstantVal (e.getAppFn.constLevels!)) args
      return ← forallTelescopeReducing t fun xs _ => do
        let mut fs : Array Json := #[]
        for x in xs, f in info.fieldNames do
          let xt ← inferType x
          if xt.hasFVar || (← isProp xt) then return ← other
          fs := fs.push (Json.arr #[f.toString, ← shape (depth - 1) xt])
        return Json.mkObj [("t", "struct"), ("name", toString (← ppExpr e)), ("fields", Json.arr fs)]
    if let some (.inductInfo ind) := env.find? n then
      let plain := ind.ctors.all fun c => match env.find? c with
        | some (.ctorInfo i) => i.numFields == 0 && i.numParams == 0
        | _ => false
      if plain && args.isEmpty && !ind.ctors.isEmpty then
        return Json.mkObj [("t", "enum"), ("name", n.toString),
          ("ctors", toJson (ind.ctors.map (·.getString!)))]
    other
  | _, _ => other

def signature (ci : ConstantInfo) : MetaM (List (String × Json)) :=
  forallTelescope ci.type fun xs r => do
    let mut args : Array Json := #[]
    for x in xs do
      unless (← x.fvarId!.getBinderInfo).isExplicit do return []
      args := args.push (← shape 6 (← inferType x))
    return [("args", Json.arr args), ("result", ← shape 6 r)]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  let env ← importModules ((mods.map ({module := ·.toName})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let act : MetaM Unit := do
    for n in names.drop 1 do
      let some ci := env.find? n.toName | continue
      let types ← if ci matches .defnInfo _ then signature ci else pure []
      IO.println (Json.mkObj (("name", toJson n) :: types)).compress
  discard <| (act.run' {} {}).toIO ctx {env}
