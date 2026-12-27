import Lean
import LeanExport.Parse
open Lean Meta Elab Command LeanExport

/-! Written by `organum use`; don't edit it. `keep_declarations N from "file"` adds what somebody else published to this project.
The file is plain data. Nothing of its author runs: Lean's kernel checks each declaration as if it were new, and what
helps to use them (fields, instances, compiled code) is made here again. All names must be in the namespace `N`. -/

namespace Organum.Kept

/-- the names of a structure's fields, read off its constructor. -/
def fields : Expr → Nat → Array Name
  | .forallE x _ b _, 0 => #[x] ++ fields b 0
  | .forallE _ _ b _, n + 1 => fields b n
  | _, _ => #[]

syntax (name := keep) "keep_declarations " ident " from " str : command

@[command_elab keep] def keepImpl : CommandElab := fun stx => do
  let space := stx[1].getId
  let given ← IO.FS.withFile (stx[3].isStrLit?.getD "") .read fun h => parseStream (.ofHandle h)
  let before ← getEnv
  for n in given.constOrder do
    let some c := given.constMap[n]? | continue
    if c matches .axiomInfo _ then throwError "it assumes {n}"
    if c.isUnsafe || c.isPartial then throwError "{n} is not safe"
    unless space.isPrefixOf ((privateToUserName? n).getD n) do throwError "{n} is outside {space}"
    if before.contains n then throwError "{n} is here already"
  let add (n : Name) (d : Declaration) : CommandElabM Unit := do
    match (← getEnv).addDeclCore 0 0 d none with
    | .ok e => setEnv e
    | .error e => throwError "Lean refuses {n}: {e.toMessageData {}}"
  for n in given.constOrder do
    if (← getEnv).contains n then continue
    match given.constMap[n]? with
    | some (.defnInfo d) => add n (.defnDecl d)
    | some (.thmInfo d) => add n (.thmDecl d)
    | some (.opaqueInfo d) => add n (.opaqueDecl d)
    | some (.inductInfo i) =>      -- its recursors are the kernel's own, whatever the file says about them
      let types ← i.all.mapM fun (m : Name) => do
        let some (.inductInfo j) := given.constMap[m]? | throwError "no type {m}"
        let ctors ← j.ctors.mapM fun (c : Name) => do
          let some (.ctorInfo k) := given.constMap[c]? | throwError "no constructor {c}"
          return ({ name := c, type := k.type } : Constructor)
        return ({ name := m, type := j.type, ctors } : InductiveType)
      add n (.inductDecl i.levelParams i.numParams types false)
    | _ => pure ()
  for n in given.constOrder do
    unless (← getEnv).contains n do throwError "{n} is not what Lean makes of the types there"
    let some (.inductInfo i) := (← getEnv).find? n | continue
    for f in [casesOnSuffix, recOnSuffix, brecOnSuffix, belowSuffix] do
      if given.constMap.contains (.str n f) then modifyEnv (markAuxRecursor · (.str n f))
    let [ctor] := i.ctors | continue
    let some (.ctorInfo c) := (← getEnv).find? ctor | continue
    let fs := fields c.type c.numParams
    if i.numIndices == 0 && fs.all fun f => given.constMap.contains (n ++ f) then
      modifyEnv (registerStructure · { structName := n, fields := fs.map fun f =>
        { fieldName := f, projFn := n ++ f, subobject? := none, binderInfo := .default } })
      for f in fs, j in [0:fs.size] do modifyEnv (addProjectionFnInfo · (n ++ f) ctor c.numParams j false)
  liftCoreM do
    for n in given.constOrder do
      if given.constMap[n]? matches some (.inductInfo _) then compileDecls (logErrors := false) #[n]
    for n in given.constOrder do
      let some (.defnInfo d) := given.constMap[n]? | continue
      -- an instance for a type from elsewhere would change what other people's statements mean
      let named ← (forallTelescopeReducing d.type fun _ t => pure t.getUsedConstants : MetaM (Array Name)).run'
      let own := named.any given.constMap.contains
      if own && (← (isClass? d.type).run').isSome then
        setReducibilityStatus n .implicitReducible
        (addInstance n .global (eval_prio default)).run'
      try compileDecls (logErrors := false) #[n] catch _ => pure ()

end Organum.Kept
