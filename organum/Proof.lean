/-! Follows `Behind.lean`. What the last decision about an answer needs from the compiled project. Usage:
`lean --run <file> Mod.A ... -- Theorem.a Challenge.a Theorem.b Challenge.b ...`. Prints one JSON line per pair: the `theorem`; `holds`, whether
Lean's kernel accepts it as a proof of what it states; `exact`, whether that is exactly the challenge, with nothing in front; and `behind`: everything that the proof leads to, each with its
`name`, what it `uses`, and whether it is an `axiom` or a `record`. Whether nothing is missing there is not for this file to say, but for
`Organum.Platform.outcome`. A challenge `-` asks about a theorem that states none.

Files that don't build on Organum, such as Lean's own and Mathlib's, can't hold a record. They stand there as one, which uses their axioms. -/

/-- by its number, whether a file builds on Organum's `Core`. -/
def onOrganum (env : Environment) : Array Bool := Id.run do
  let mut out : Std.HashMap Name Bool := {}
  let mut all := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do      -- a file comes after those that it imports
    let on := m == `Organum.Core || d.imports.any fun i => out.getD i.module true
    out := out.insert m on
    all := all.push on
  return all

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mods, pairs) := args.span (· != "--")
  let env ← importModules ((mods.map ({module := ·.toName})).toArray) {} (trustLevel := 1024)
  let on := onOrganum env
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with | some i => on.getD i.toNat true | none => true
  let rec go (l : List String) : IO Unit := match l with
    | t :: c :: more => do
      let (n, c) := (t.toName, c.toName)
      let (holds, exact) := match env.find? n with
        | some (.thmInfo i) =>
          let holds := (env.toKernelEnv.addDecl {} (.thmDecl { name := `Accepted, levelParams := i.levelParams, type := i.type, value := mkConst n (i.levelParams.map mkLevelParam) })) matches .ok _
          (holds, holds && i.type.consumeMData.getAppFn.isConstOf c && i.levelParams.isEmpty)
        | _ => (false, false)
      let ((), seen) := (reach env n).run {}
      let (mine, others) := seen.toList.partition ours
      let made := makesRecord env mine
      let axioms := others.filter fun m => (env.find? m) matches some (.axiomInfo _)
      let entry (n : String) (uses : List String) (ax record : Bool) := Json.mkObj [("name", n), ("uses", toJson uses), ("isAxiom", ax), ("isRecord", record)]
      let rest := "what comes with Lean"
      let rows := mine.map fun m =>
        let (own, other) := (usedBy env m).partition ours
        entry m.toString (own.map toString ++ if other.isEmpty then [] else [rest]) ((env.find? m) matches some (.axiomInfo _)) ((env.find? m).any (isRecord env) || made.contains m)
      IO.println (Json.mkObj [("theorem", t), ("holds", holds), ("exact", exact),
        ("behind", toJson (rows ++ [entry rest (axioms.map toString) false false] ++ axioms.map fun a => entry a.toString [] true false))]).compress
      go more
    | _ => return
  go (pairs.drop 1)
