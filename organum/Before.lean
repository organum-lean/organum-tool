import Lean
open Lean Meta Elab

/-! Runs answers to challenges, for the places in organum.toml where the project asks for it. Usage:
`lake env lean --run Before.lean Mod.A Mod.B ... -- Namespace Open.This Open.That ... -- Challenge.a ... -- "f data.value" ...`

Each expression must apply a definition of the project to data, and give a list of texts. It is run only if a theorem of the
project, or of one it uses, says that this very definition meets one of the challenges given. Prints one JSON line per expression: `says`, the
texts, with the `answer` that ran, the `challenge` it meets and the `theorem` that proves it; or `why` it wasn't run. -/

/-- the theorem, if there is one, that states a challenge about `f` outright. -/
def proofOf (env : Environment) (mods : List Name) (challenges : List Name) (f : Name) : Option (Name × Name) := Id.run do
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some (.thmInfo t) := env.find? n | continue
      let says := t.type.consumeMData
      let some c := says.getAppFn.constName? | continue
      if challenges.contains c && says.getAppArgs.any (·.isConstOf f) && t.levelParams.isEmpty then return some (c, n)
  return none

/-- why it may not run, if something it uses does more than calculate: Lean's functions that read files, start programs or
use the network all take the outside world (`IO.RealWorld`) and give it back, so nothing here may mention that. Nor may
the project's own definitions, or those it took in, say that other code runs in their place. -/
def outside (env : Environment) (mods : List Name) (e : Expr) : Option String := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut left := 1000000
  while !todo.isEmpty && left > 0 do
    left := left - 1
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``IO.RealWorld then return some "it uses something that can reach outside Lean, such as files or the network"
    let some c := env.find? n | continue
    if c matches .thmInfo _ then continue                       -- proofs don't run
    let instead := Compiler.getImplementedBy? env n
    let own := (env.getModuleIdxFor? n).any fun i => mods.contains env.header.moduleNames[i.toNat]!
    if own && (instead.isSome || isExtern env n || c.isUnsafe || c.isPartial) then return some s!"{n} runs other code than its definition says"
    todo := c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD [] ++ instead.toList ++ todo
  return if left == 0 then some "it uses too much to look through" else none

unsafe def one (mods challenges : List Name) (text : String) : TermElabM Json := do
  let no (why : String) := return Json.mkObj [("why", why)]
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `term text | no "Lean can't read it"
  let strings := mkApp (mkConst ``List [.zero]) (mkConst ``String)
  let e ← try
      let e ← Term.elabTermEnsuringType stx strings
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    catch x => return ← no s!"Lean doesn't accept it as a list of texts: {← x.toMessageData.toString}"
  if e.hasSorry || e.hasMVar then return ← no "Lean doesn't accept it as a list of texts"
  let some f := e.getAppFn.constName? | no "it must be an answer applied to data, such as `ask reports.value`"
  let some (c, t) := proofOf env mods challenges f | no s!"no theorem says that {f} meets a certified challenge"
  let odd := (← collectAxioms t).filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless odd.isEmpty do return ← no s!"{t} is not proved from Lean's three axioms alone"
  if let some why := outside env mods e then return ← no why
  if let some f ← IO.getEnv "ORGANUM_READY" then IO.FS.writeFile f ""      -- from here on, time and memory count
  let said ← try evalExpr (List String) strings e catch x => return ← no s!"it can't be run: {← x.toMessageData.toString}"
  return Json.mkObj [("answer", f.toString), ("challenge", c.toString), ("theorem", t.toString), ("says", toJson said)]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, rest) := args.span (· != "--")
  let (names, rest) := (rest.drop 1).span (· != "--")
  let (challenges, rest) := (rest.drop 1).span (· != "--")
  let mods := mods.map String.toName
  let some (here :: opens) := some (names.map String.toName) | throw <| IO.userError "no namespace"
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (loadExts := true)
  let opened := opens.map (OpenDecl.simple · [])
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0, currNamespace := here, openDecls := opened}
  let act : MetaM Unit := do
    for text in rest.drop 1 do
      IO.println (← (one mods (challenges.map String.toName) text).run').compress
  discard <| (act.run' {} {}).toIO ctx {env}
