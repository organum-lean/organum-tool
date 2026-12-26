/-! What is left of a project's claims when Lean no longer accepts all of them. Follows `Why.lean` in one file. Usage:
`lean --run <file> FOLDER Mod.A=path/A.lean Mod.B=path/B.lean ... -- Mod.All ...`

Reads the files again in the order given, and saves each compiled in FOLDER although it has errors, so that the files
that import it can be read too. Lean leaves out a proof it doesn't accept and goes on. FOLDER must come first in
`LEAN_PATH`. Prints one JSON line per error (`module`, `line`, `text`), then one per claim of the files after `--` that
is not proved any more: its `claim` and what `organumWhy` says about it. -/
open Lean Meta Elab

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let folder :: args := args | throw <| IO.userError "no folder"
  let (files, all) := args.span (· != "--")
  for f in files do
    let [m, path] := f.splitOn "=" | throw <| IO.userError f
    enableInitializersExecution
    let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
    let (header, parser, messages) ← Parser.parseHeader ctx
    let (env, messages) ← processHeader header {} messages ctx (mainModule := m.toName)
    let s ← IO.processCommands ctx parser (Command.mkState env messages {})
    for msg in s.commandState.messages.toList do
      if msg.severity == .error then
        IO.println (Json.mkObj [("module", m), ("line", msg.pos.line), ("text", (← msg.data.toString).trimAscii.toString)]).compress
    let out := modToFilePath folder m.toName "olean"
    if let some d := out.parent then IO.FS.createDirAll d
    writeModule s.commandState.env out
  enableInitializersExecution
  let mods := (all.drop 1).map String.toName
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (loadExts := true)
  let act : MetaM Unit := do
    for m in mods do
      let some idx := env.getModuleIdx? m | continue
      for n in env.header.moduleData[idx.toNat]!.constNames do
        let some (.thmInfo t) := env.find? n | continue
        if (← findDeclarationRanges? n).isNone || !(← collectAxioms n).contains ``sorryAx then continue
        let said ← withTheReader Core.Context ({· with currNamespace := n.getPrefix}) (organumWhy t.type)
        IO.println (said.setObjVal! "claim" (toJson n.toString)).compress
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  discard <| (act.run' {} {}).toIO ctx {env}
