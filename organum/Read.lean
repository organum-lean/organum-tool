/-! Follows `Behind.lean`. What a person reads about each declaration, and what each theorem says about the paper's claims. Usage:
`lake env lean --run Read.lean Mod.A Mod.B ... -- Claim.a Claim.b ...`. Prints one JSON line per
declaration the author wrote:

* `doc`: its description, if any; `says`: for a theorem, its statement;
* `numbers`: the numbers a theorem's statement gives: its quoted strings if all are numbers (`Prints x "0.246"`),
  else what it says something equals (`count = 3`, `counts = [3, 4]`);
* `holding`: the definitions it speaks of that have figures or text typed into them, records left out;
* `typed`: whether a theorem that names no record has figures or text typed into it, so that a reader should be told;
* `about`: what a theorem's conclusion says about each `claim` it names: whether it `holds`, what it `assumes`, whether it is `bare` of anything in front, which
  other claims it follows `from`, the `records` it is applied to, and `fixed`: whether it is about definite results;
* `defined`: for a claim, all it is defined from, as text to hash;
* `asks`: whether it is a definition or structure that gives a `Prop`; `meaning`: like `defined`, but with what records hold left
  out, so that correcting a record does not change it; `uses`: the records it names.

What each claim rests on comes from Organum's own `scripts/Entries.lean`, not from here. -/

/-- every quoted string of a statement. -/
partial def strings : Expr → Array String
  | .lit (.strVal s) => #[s]
  | .app f a => strings f ++ strings a
  | .lam _ t b _ | .forallE _ t b _ => strings t ++ strings b
  | .letE _ t v b _ => strings t ++ strings v ++ strings b
  | .mdata _ e | .proj _ _ e => strings e
  | _ => #[]

/-- `m` with its last `e` digits after the point. -/
def decimal (m e : Nat) : String :=
  let s := toString m
  let s := "".pushn '0' (e + 1 - s.length) ++ s
  if e == 0 then s else (s.take (s.length - e)).toString ++ "." ++ (s.drop (s.length - e)).toString

/-- a number written out: `3`, `-3` or `0.25`. -/
partial def number? (e : Expr) : Option String :=
  if e.isAppOfArity ``Neg.neg 3 then ("-" ++ ·) <$> number? e.appArg!
  else if e.isAppOfArity ``OfScientific.ofScientific 5 then do
    let a := e.getAppArgs
    guard (a[3]!.isConstOf ``true)
    return decimal (← a[2]!.rawNatLit? <|> a[2]!.nat?) (← a[4]!.rawNatLit? <|> a[4]!.nat?)
  else toString <$> e.nat?

partial def list? (e : Expr) : Option (Array String) :=
  if e.isAppOfArity ``List.cons 3 then return #[← number? e.appFn!.appArg!] ++ (← list? e.appArg!)
  else if e.isAppOfArity ``List.nil 1 then some #[] else none

/-- how many figures and texts are written out in an expression. 0 and 1 are left out, since ordinary mathematics is full of them. -/
partial def literals : Expr → Nat
  | .lit (.strVal s) => if s.isEmpty then 0 else 1
  | .lit (.natVal n) => if n < 2 then 0 else 1
  | e@(.app f a) =>
    if (number? e).isSome then (if e.isAppOf ``OfScientific.ofScientific then 1 else if (e.nat?.getD 2) < 2 then 0 else 1)
    else literals f + literals a
  | .lam _ t b _ | .forallE _ t b _ => literals t + literals b
  | .letE _ t v b _ => literals t + literals v + literals b
  | .mdata _ e | .proj _ _ e => literals e
  | _ => 0

/-- the most figures and texts in one list written out. -/
partial def inOneList (e : Expr) : Nat :=
  if e.isAppOfArity ``List.cons 3 then literals e
  else match e with
  | .app f a => max (inOneList f) (inOneList a)
  | .lam _ t b _ | .forallE _ t b _ => max (inOneList t) (inOneList b)
  | .letE _ t v b _ => max (inOneList t) (max (inOneList v) (inOneList b))
  | .mdata _ e | .proj _ _ e => inOneList e
  | _ => 0

def equals (e : Expr) : Array String :=
  if e.isAppOfArity ``Eq 3 then ((#[·]) <$> number? e.appArg! <|> list? e.appArg!).getD #[] else #[]

/-- a number as people print it: digits, points and commas, perhaps a sign. -/
def printed (s : String) : Bool :=
  let ds := if s.startsWith "-" || s.startsWith "+" then s.toList.drop 1 else s.toList
  ds.any Char.isDigit && ds.all fun c => c.isDigit || c == '.' || c == ','

def numbers (t : Expr) : Array String :=
  let s := strings t
  if !s.isEmpty && s.all printed then s else equals t

/-- every Organum name reachable from an expression, stopping at records. -/
partial def named (env : Environment) (e : Expr) : StateM NameSet Unit := do
  for n in e.getUsedConstants do
    if (← get).contains n || !(`Organum).isPrefixOf n then continue
    modify (·.insert n)
    let some ci := env.find? n | continue
    unless isRecord env ci do (ci.value?.forM (named env))

/-- the parts of `A ∧ B ∧ ...`, seeing through `let`. -/
partial def parts : Expr → List Expr
  | .mdata _ e => parts e
  | .letE _ _ v b _ => parts (b.instantiate1 v)
  | e => match e.and? with | some (a, b) => parts a ++ parts b | none => [e]

/-- the claim a statement is about, and whether it says that it holds. -/
def claimOf (claims : List Name) (e : Expr) : Option (Name × Bool × Expr) := do
  let (holds, c) := match e.not? with | some p => (false, p) | none => (true, e)
  let n ← c.getAppFn.constName?
  guard (claims.contains n)
  return (n, holds, c)

def about (claims : List Name) (t : Expr) : MetaM (List Json) :=
  forallTelescope t fun xs c => do
    let mut assumes := #[]
    let mut links := #[]
    for x in xs do
      let xt ← inferType x
      if ← isProp xt then
        match claimOf claims xt with
        | some (n, true, _) => links := links.push n.toString
        | _ => assumes := assumes.push (toString (← ppExpr xt))
      else if !c.containsFVar x.fvarId! && !(← xs.anyM fun y => return (← inferType y).containsFVar x.fvarId!) then assumes := assumes.push s!"that there is a {← ppExpr xt}"      -- nothing is said about it, and there may be none
    let env ← getEnv
    return (parts c).filterMap fun p => do
      let (n, holds, c) ← claimOf claims p
      let ((), used) := (c.getAppArgs.forM (named env)).run {}
      let rs := used.toList.filter fun m => (env.find? m).any (isRecord env)
      return Json.mkObj [("claim", toJson n.toString), ("holds", toJson holds), ("assumes", toJson assumes),
        ("bare", toJson xs.isEmpty), ("from", toJson links), ("records", toJson (rs.map toString)), ("fixed", toJson (!c.hasFVar)),
        ("numbers", toJson (c.getAppArgs.filterMap number?))]

/-- everything in the project's own files that a claim is defined from, as Lean's kernel has it. Proofs are left out:
    which proof is given changes nothing in what is said. With `closed`, a record gives only its name and type. -/
partial def definition (env : Environment) (mods : Array Nat) (closed : Bool) (n : Name) : StateM (NameSet × Array (Name × String)) Unit := do
  if (← get).1.contains n then return
  modify fun (s, o) => (s.insert n, o)
  let some idx := env.getModuleIdxFor? n | return
  if !mods.contains idx.toNat then return
  let some ci := env.find? n | return
  let value := if ci matches .thmInfo _ || (closed && isRecord env ci) then none else ci.value?
  modify fun (s, o) => (s, o.push (n, s!"{ci.type.dbgToString} := {(value.map Expr.dbgToString).getD ""}"))
  let more := match ci with | .inductInfo i => i.ctors.toArray | _ => #[]
  for m in ci.type.getUsedConstants ++ ((value.map Expr.getUsedConstants).getD #[]) ++ more do definition env mods closed m

/-- whether a statement that names no record holds typed-in data: it speaks of definite things and has figures in it, or in
    a value it uses. Single figures in a rule about everything, such as limits, are not data; a list of them is. -/
def typedIn (env : Environment) (mods : Array Nat) (t : Expr) : Bool :=
  let ((), said) := (named env t).run {}
  let data := said.toList.filterMap fun n => do
    let ci ← env.find? n
    let idx ← env.getModuleIdxFor? n
    guard (mods.contains idx.toNat && ci matches .defnInfo _ && !ci.type.isForall)
    ci.value?
  !(said.toList.any fun n => (env.find? n).any (isRecord env)) &&
    ((if t.isForall then inOneList t > 2 else literals t > 0) || data.any (literals · > 0))

/-- the project's own definitions of one definite thing, below a statement, that have figures or text written into them. A record isn't one. -/
def holding (env : Environment) (mods : Array Nat) (t : Expr) : List String :=
  let ((), said) := (named env t).run {}
  said.toList.filterMap fun n => do
    let ci ← env.find? n
    let idx ← env.getModuleIdxFor? n
    guard (mods.contains idx.toNat && ci matches .defnInfo _ && !ci.type.isForall && !isRecord env ci)
    guard (literals (← ci.value?) > 0)
    return n.toString

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, claims) := args.span (· != "--")
  let mods := mods.map String.toName
  let claims := (claims.drop 1).map String.toName
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let idxs := (mods.filterMap env.getModuleIdx?).toArray.map (·.toNat)
  let act : MetaM Unit := do
    for mod in mods do
      let some idx := env.getModuleIdx? mod | continue
      for n in env.header.moduleData[idx.toNat]!.constNames do
        let some ci := env.find? n | continue
        if (← findDeclarationRanges? n).isNone && !claims.contains n then continue      -- generated by Lean, or somebody else's
        let doc := ((← findDocString? env n).getD "").trimAscii.toString
        let mut fields := [("name", toJson n.toString), ("module", toJson ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString)), ("doc", toJson doc)]
        if ci matches .thmInfo _ then
          fields := fields ++ [("says", toJson (toString (← ppExpr ci.type))), ("numbers", toJson (numbers ci.type))]
            ++ [("about", toJson (← about claims ci.type)), ("typed", toJson (typedIn env idxs ci.type)), ("holding", toJson (holding env idxs ci.type))]
        if claims.contains n then
          let ((), _, defs) := (definition env idxs false n).run ({}, #[])
          fields := fields ++ [("defined", toJson (defs.map fun (m, t) => #[m.toString, t]))]
          let claim ← forallTelescope ci.type fun xs r => return r.isProp && !xs.isEmpty
          let ((), _, meaning) := (definition env idxs true n).run ({}, #[])
          let asks ← forallTelescope ci.type fun _ r => return r.isProp && (ci matches .defnInfo _ | .inductInfo _)
          let uses := meaning.filter fun (m, _) => (env.find? m).any (isRecord env)
          fields := fields ++ [("claim", toJson claim), ("asks", toJson asks), ("uses", toJson (uses.map (·.1.toString))),
            ("meaning", toJson (meaning.map fun (m, t) => #[m.toString, t]))]
        IO.println (Json.mkObj fields).compress
  discard <| (act.run' {} {}).toIO ctx {env}
