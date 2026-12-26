import LeanExport.Basic
open Lean LeanExport

/-! A project's declarations as plain data, without those it imports. Usage: `lake env lean --run Pack.lean Mod.A Mod.B ...`.
The format is Lean's own (`leanexport`), so other checkers can read it too. -/

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := mods.toArray.map String.toName
  let env ← importModules (mods.map ({ module := · })) {}
  let mine := mods.filterMap env.getModuleIdx?
  let (own, others) := env.constants.toList.partition fun (n, _) => (env.getModuleIdxFor? n).any mine.contains
  M.run env do
    let _ ← initState env []
    modify fun s => { s with visitedConstants := others.foldl (fun s (n, _) => s.insert n) {} }
    dumpMetadata
    for (n, c) in own do
      unless c.isUnsafe || c.isPartial do dumpConstant n
