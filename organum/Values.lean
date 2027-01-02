import Lean
/-! How a proof can take the values of definitions from theorems that are there, in place of working them out again. Usage:
`lean --run Values.lean PROJECT Mod.A Mod.B ... -- NAME`

A theorem counts if it is called `c_is` and says `c = v` of a definition `c` of the project. Prints what to unfold in `NAME`, outermost first, until
those definitions stand open, and the theorems to use. What is behind such a definition is left alone. -/
open Lean Meta

unsafe def main (args : List String) : IO Unit := do
  let (root :: mods, [_, name]) := args.span (· != "--") | throw <| IO.userError "give a project, its modules, -- and a name"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => ({ module := m.toName } : Import)).toArray {} (loadExts := true)
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => root.toName.isPrefixOf env.header.moduleNames[i.toNat]!
  let proved (c : Name) : Option Name := do
    let t := c.appendAfter "_is"
    let .thmInfo i ← env.find? t | none
    let (_, l, _) ← i.type.eq?
    guard (l.isConstOf c)
    return t
  let top := name.toName
  /- for each name that was visited: whether a proved value is behind it. Then what to unfold, and what to use -/
  let rec visit (c : Name) : StateM (NameMap Bool × List Name × List Name) Bool := do
    if let some known := (← get).1.find? c then return known
    if c != top then if let some t := proved c then
      modify fun (seen, unfold, use) => (seen.insert c true, unfold, t :: use)
      return true
    modify fun (seen, rest) => (seen.insert c false, rest)
    unless ours c && (c == top || !isPrivateName c) do return false
    let some (.defnInfo d) := env.find? c | return false
    let mut any := false
    for m in d.value.getUsedConstants do
      if ← visit m then any := true
    if any then modify fun (seen, unfold, use) => (seen.insert c true, c :: unfold, use)
    return any
  let (_, _, unfold, use) := (visit top).run ({}, [], [])
  IO.println (Json.mkObj [("unfold", toJson (unfold.map toString)), ("use", toJson (use.map toString))]).compress
