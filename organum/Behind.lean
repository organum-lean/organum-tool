import Lean
open Lean Meta

/-! What is behind a declaration, read from the kernel's data. This stands in front of the other scripts that need it (project.py, `script`).
Organum's own `scripts/Entries.lean` finds records in the same way. -/

/-- what a declaration uses itself: in its type, its value or proof, and its constructors. -/
def usedBy (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) ++
      (match ci with | .inductInfo i => i.ctors.toArray | _ => #[])).toList
  | none => []

/-- everything behind a declaration, and itself, without what is to be left `out`. -/
partial def reach (env : Environment) (n : Name) (out : Name → Bool := fun _ => false) : StateM NameSet Unit := do
  if (← get).contains n || out n then return
  modify (·.insert n)
  for m in usedBy env n do reach env m out

/-- whether it comes with Lean itself, so that it can't rest on a record. -/
def isLeans (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot

/-- a record is a value whose type comes down to `Record α`, under whatever name that type goes. -/
def isRecord (env : Environment) (ci : ConstantInfo) : Bool :=
  !(ci matches .thmInfo _) && (ci.type.isAppOf `Organum.Record ||
    match Kernel.whnf env {} ci.type with | .ok t => t.isAppOf `Organum.Record | .error _ => false)

/-- what a record says it was made from: the names that it writes in front of its value, as `let _madeFrom := NAME`. -/
partial def madeFrom : Expr → List Name
  | .letE n _ v b _ => (if n == `_madeFrom || n == `madeFrom then v.getAppFn.constName?.toList else []) ++ madeFrom b
  | .mdata _ e => madeFrom e
  | _ => []

/-- the records written out inside an expression. -/
partial def writtenOut (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, o) => (s.insert e, o)
  match e with
  | .app .. =>
    if e.getAppFn.isConstOf `Organum.Record.mk then modify fun (s, o) => (s, o.push e) else writtenOut e.getAppFn
    for a in e.getAppArgs do writtenOut a
  | .const `Organum.Record.mk _ => modify fun (s, o) => (s, o.push e)
  | .lam _ t b _ | .forallE _ t b _ => writtenOut t; writtenOut b
  | .letE _ t v b _ => writtenOut t; writtenOut v; writtenOut b
  | .mdata _ e | .proj _ _ e => writtenOut e
  | _ => return

/-- a value without the `let`s in front of it that it doesn't use, such as those that say what a record was made from. -/
partial def withoutLets : Expr → Expr
  | e@(.letE _ _ _ b _) => if b.hasLooseBVar 0 then e else withoutLets (b.lowerLooseBVars 1 1)
  | .mdata _ e => withoutLets e
  | e => e

/-- of all that is behind a declaration, what makes a record without being one: nobody entered that. Writing out a record that is there
    too, as Lean does in some proofs, makes nothing new. What comes with Organum's own `Core` is left out, by the file it is in. -/
def makesRecord (env : Environment) (behind : List Name) : List Name :=
  let there := (behind.filterMap fun n => (env.find? n).bind fun c => if isRecord env c then c.value? (allowOpaque := true) else none).map withoutLets
  behind.filter fun n => env.getModuleIdxFor? n != env.getModuleIdx? `Organum.Core && match env.find? n with
    | some c => !isRecord env c && match c.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.contains `Organum.Record.mk && ((writtenOut v).run ({}, #[])).2.2.any (!there.contains ·)
      | none => false
    | none => false
