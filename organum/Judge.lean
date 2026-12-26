import Lean
open Lean Meta

/-! Whether a file answers a challenge. Usage:
`lean --run Judge.lean Challenge.Module Answer.Module Organum.X.Challenge`

The challenge was compiled with the project, before the answer was. Both compiled files are loaded here as data, so
nothing in the answer runs, and nothing it declares can change how the challenge reads. For each theorem of the answer
that states the challenge, the kernel is asked whether its proof proves that.

Prints one JSON line: `ok`, `why` if not, and `answers`: for each, the `theorem`, what it `says`, the `axioms` and
`records` that the challenge and the proof rest on, the records that the answer's own statement is `about`, and the words `defined` in the answer that its statement uses. -/

/-- every constant reachable from `n`, through types, values and proofs. -/
partial def reach (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  let more := match ci with | .inductInfo i => i.ctors.toArray | _ => #[]
  for m in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) ++ more do
    reach env m

def refuse (why : String) : IO Unit := IO.println (Json.mkObj [("ok", false), ("why", why)]).compress

/-- a statement as the project itself would print it, if it uses only the project's words. -/
def shown (clean env : Environment) (e : Expr) : IO String := do
  let from_ := if e.getUsedConstants.all clean.contains then clean else env
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let ((s, _), _) ← ((do return toString (← ppExpr e) : MetaM String).run {} {}).toIO ctx {env := from_}
  return s

unsafe def main (args : List String) : IO Unit := do
  let [cm, am, c] := args.map String.toName | throw <| IO.userError "three names"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let clean ← importModules #[{module := cm}] {} (trustLevel := 1024) (loadExts := true)
  let some want := clean.find? c | throw <| IO.userError "no challenge"
  let env ← try importModules #[{module := cm}, {module := am}] {} (loadExts := false)
    catch e => return ← refuse s!"it can't be loaded beside the project: {e}"
  let some got := env.find? c | return ← refuse "the challenge is gone"
  unless got.value? == want.value? && got.type == want.type do return ← refuse "the challenge changed"
  let some idx := env.getModuleIdx? am | return ← refuse "it can't be loaded"
  let own := env.header.moduleData[idx.toNat]!.constNames
  let mut found : Array Json := #[]
  let mut near := ""
  for n in own do
    let some (.thmInfo t) := env.find? n | continue
    let says := t.type.consumeMData
    unless says.getAppFn.isConstOf c do
      if says.not?.any (·.getAppFn.isConstOf c) then near := s!"{n} proves that it does not hold"
      else if says.getForallBody.getAppFn.isConstOf c then near := s!"{n} proves it only under a condition"
      continue
    unless t.levelParams.isEmpty do return ← refuse s!"{n} has universe parameters"
    let d := Declaration.thmDecl { name := `Accepted, levelParams := [], type := t.type, value := mkConst n }
    if let .error _ := env.toKernelEnv.addDecl {} d then return ← refuse s!"{n} does not prove what it says"
    let ((), seen) := (reach env n).run {}
    let ((), inSays) := (t.type.getUsedConstants.forM (reach env)).run {}
    let ((), inArgs) := (says.getAppArgs.forM fun (a : Expr) => a.getUsedConstants.forM (reach env)).run {}
    let names (p : ConstantInfo → Bool) (s : NameSet) := toJson ((s.toList.filter fun m => (env.find? m).any p).map toString)
    found := found.push <| Json.mkObj [("theorem", n.toString), ("says", ← shown clean env says),
      ("axioms", names (· matches .axiomInfo _) seen), ("records", names (·.type.isAppOf `Organum.Record) seen),
      ("about", names (·.type.isAppOf `Organum.Record) inArgs),
      ("defined", names (fun ci => own.contains ci.name && !(ci matches .thmInfo _ | .ctorInfo _ | .recInfo _)) inSays)]
  if found.isEmpty then return ← refuse (if near.isEmpty then "no theorem in it states the challenge" else near)
  IO.println (Json.mkObj [("ok", true), ("answers", toJson found)]).compress
