import Lean
open Lean Meta

/-! What a local project's Lean files declare, read from the kernel's data.
Usage: `lake env lean --run Index.lean Mod.A Mod.B ...`; prints one JSON line per declaration:

* `kind`: `record` (type `Record α`), `claim` (a theorem) or `word` (anything else);
* `lines`: where it is in its file;
* `axioms`: as `#print axioms` lists them;
* `records`: for a claim, every record it reaches through definitions and proofs;
* `words`: for a claim, the definitions and instances outside Core its statement reaches;
* `origin`: a record's route and source;
* `args`, `result`: for a word, the types it takes and gives, where data of that type can be written out.

The kinds, records and words follow Organum's own `scripts/Entries.lean`, for files of any name. -/

def isRecord (ci : ConstantInfo) : Bool := ci.type.isAppOf `Organum.Record

/-- a declaration the author wrote, as opposed to one Lean generated. -/
def isAuthored (env : Environment) (n : Name) : MetaM Bool := do
  if (← findDeclarationRanges? n).isNone then return false
  let generated (m : Name) := match env.find? m with
    | some (.ctorInfo _) | some (.recInfo _) => true
    | _ => m.isInternalDetail || isPrivateName m || isAuxRecursor env m ||
      isNoConfusion env m || (env.getProjectionFnInfo? m).isSome || isInstanceCore env m
  return !generated n && !(isInstanceCore env n.getPrefix)

/-- every constant reachable from `n` that is declared here or in Organum. -/
partial def reach (env : Environment) (here : Name → Bool) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n || !here n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  let used := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
  for m in used do reach env here m

def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | _ => return ""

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
  let mods := args.map String.toName
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let home := mods.filterMap env.getModuleIdx?
  let core := env.getModuleIdx? `Organum.Core
  let here (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => home.contains i || (`Organum).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let act : MetaM Unit := do
    for mod in mods do
      let some idx := env.getModuleIdx? mod | continue
      for n in env.header.moduleData[idx.toNat]!.constNames do
        if !(← isAuthored env n) then continue
        let some ci := env.find? n | continue
        let kind := if isRecord ci then "record" else if ci matches .thmInfo _ then "claim" else "word"
        let mut fields : List (String × Json) :=
          [("name", toJson n.toString), ("module", toJson mod.toString), ("kind", toJson kind),
           ("axioms", toJson ((← collectAxioms n).toList.map toString)),
           ("lines", toJson (match ← findDeclarationRanges? n with
             | some r => [r.range.pos.line, r.range.endPos.line] | none => []))]
        if kind == "claim" then
          let ((), seen) := (reach env here n).run {}
          let ((), said) := (ci.type.getUsedConstants.forM (reach env here)).run {}
          let mut words : List Name := []
          for m in said.toList do
            let some mi := env.find? m | continue
            if env.getModuleIdxFor? m == core || isRecord mi || mi matches .thmInfo _ then continue
            if isInstanceCore env m || (← isAuthored env m) then words := m :: words
          fields := fields ++
            [("records", toJson ((seen.toList.filter fun m => (env.find? m).any isRecord).map toString)),
             ("words", toJson (words.reverse.map toString))]
        if kind == "record" && ci.levelParams.isEmpty then
          let i ← mkAppM `Organum.Record.intake #[mkConst n]
          let route ← str (← mkAppM `Organum.Intake.route #[i])
          let source ← str (← mkAppM `Organum.Intake.source #[i])
          fields := fields ++ [("origin", Json.mkObj [("route", route), ("source", source)])]
        if kind == "word" && ci matches .defnInfo _ then
          fields := fields ++ (← signature ci)
        IO.println (Json.mkObj fields).compress
  discard <| (act.run' {} {}).toIO ctx {env}
