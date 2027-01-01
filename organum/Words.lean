import Lean
open Lean Meta

/-! Challenges and definitions in plain words, by fixed rules, for a person who doesn't read Lean.
Usage: `lake env lean --run Words.lean Mod.A Mod.B ... -- Name.a Name.b ...`. Prints one JSON line per name asked for and per definition of
somebody's own that it rests on.

It reads what Lean's kernel holds, not the text of the files. Each piece of the result says where it comes from:
* `rule`: words that a rule here wrote; `value`: a number or text that stands in the Lean; `var`: a name for something that varies;
* `name`: somebody's own name for a definition, a record or a field, with `to`, its full name. A name proves nothing about what it stands for;
* `lean`: a gap. No rule covers it, so the Lean itself stands there.

Nothing is left out in silence: `left` lists every definition, number and text of the Lean that the words don't show.
First the wrappers around a statement are opened. Lean's kernel checks that the opened statement is the same as the one asked for (`same`). -/

inductive Piece where
  | rule (s : String) | value (s : String) | var (s : String) | name (s : String) (to : Name) | lean (s : String)
  deriving Inhabited

abbrev Line := Array Piece

/-- a line, perhaps with lines below it. `any` and `all` say how those belong together, `then` that they come one after the other. -/
inductive Block where
  | mk (line : Line) (below : Array Block)
  deriving Inhabited

def Piece.json : Piece → Json
  | .rule s => Json.arr #["rule", s] | .value s => Json.arr #["value", s] | .var s => Json.arr #["var", s]
  | .name s n => Json.arr #["name", s, n.toString] | .lean s => Json.arr #["lean", s]
partial def Block.json : Block → Json
  | .mk l b => Json.mkObj [("line", Json.arr (l.map Piece.json)), ("below", Json.arr (b.map Block.json))]

/-- a part of a wrapper, such as `found` of an argument: where it comes from, what stands in for it, and what it is. -/
structure Part where
  field : Name
  /-- what it is a part of. -/
  whole : Name
  hole  : MVarId
  value : Expr

structure Told where
  /-- every constant, number and text that the words show. -/
  shown : Std.HashMap String Nat := {}
  links : Array Name := #[]
  notes : Array String := #[]
  gaps  : Nat := 0
  steps : Nat := 0

structure Scope where
  parts : Array Part := #[]
  /-- the variables in scope, by the names that the words use. -/
  vars : List (FVarId × String) := []

abbrev R := ReaderT Scope (StateRefT Told MetaM)

def r (s : String) : Line := #[.rule s]
def note (s : String) : R Unit := modify fun x => if x.notes.contains s then x else { x with notes := x.notes.push s }
def show' (s : String) : R Unit := modify fun x => { x with shown := x.shown.insert s (x.shown.getD s 0 + 1) }
def link (n : Name) : R Unit := do
  show' n.toString
  let n := match (← getEnv).find? n with | some (.ctorInfo c) => c.induct | _ => n
  if ← isMatcher n then return
  modify fun x => if x.links.contains n then x else { x with links := x.links.push n }

/-- what comes with Lean itself. Only of these does a rule know the meaning. -/
def isLeans (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot
  | none => false

/-- `divergentPeriod` as "divergent period". Short names and those with other signs stay as they are. -/
def spaced (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  for h : i in [0:cs.size] do
    let c := cs[i]
    let before := if i == 0 then ' ' else cs[i - 1]!
    let next := (cs[i + 1]?).getD ' '
    if c == '_' then out := out.push ' '
    else if c.isUpper && (before.isLower || before.isDigit || (before.isUpper && next.isLower)) then
      out := (out.push ' ').push (if next.isUpper || !next.isLower then c else c.toLower)
    else out := out.push c
  return out.trimAscii.toString

def own (n : Name) : R Line := do
  link n
  let s := match n with | .str _ s => s | _ => n.toString
  return #[.name (spaced s) n]

def freshName (n : Name) (ty : Expr) : R String := do
  let used := (← read).vars.map (·.2)
  let base := match n.eraseMacroScopes with | .str _ s => if n.hasMacroScopes || s.startsWith "_" || s.startsWith "x_" then "x" else s | _ => "x"
  let base := if base == "x" && ty.isAppOf ``Nat then "n" else base
  if !used.contains base then return base
  for i in [2:1000] do
    if !used.contains s!"{base}{i}" then return s!"{base}{i}"
  return base

/-- opens a binder under a name that nothing else in scope has. -/
def bind {α : Type} (n : Name) (ty : Expr) (f : Expr → String → R α) : R α := do
  let s ← freshName n ty
  withLocalDeclD (.mkSimple s) ty fun x => withReader (fun c => { c with vars := (x.fvarId!, s) :: c.vars }) (f x s)

/-- whether a definition only hands on what it is given: `f x k = k x`, whatever `x` and `k` are. Such functions tell Lean how to compute
and change nothing. Lean proves it here, or it counts as an ordinary definition. -/
partial def handsOn (f : Name) : MetaM Bool := do
  let env ← getEnv
  let thm := `Organum.Words.handsOn ++ f
  if env.contains thm then return true
  let some (.defnInfo d) := env.find? f | return false
  if isLeans env f || !d.levelParams.isEmpty then return false
  let some t ← forallTelescope d.type (fun xs _ => do
    if xs.size != 3 then return none
    let .forallE _ a _ _ ← inferType xs[2]! | return none
    if !(← inferType xs[0]!).isSort || !(← withReducible <| isDefEq a (← inferType xs[1]!)) then return none
    return some (← mkForallFVars xs (← mkEq (mkAppN (mkConst f) xs) (mkApp xs[2]! xs[1]!)))) | return false
  let mut with' := #[s!"_root_.{f}"]
  let rules := (← try getEqnsFor? f catch _ => pure none).getD #[]
  let now ← getEnv
  for g in d.value.getUsedConstants ++ rules.flatMap (fun q => ((now.find? q).map (·.type.getUsedConstants)).getD #[]) do
    if g != f && !isLeans env g then if ← handsOn g then with' := with'.push s!"_root_.{`Organum.Words.handsOn ++ g}"
  let text := s!"(intro α x; induction x <;> intro k <;> simp_all [{", ".intercalate with'.toList}])"
  let .ok tac := Parser.runParserCategory (← getEnv) `tactic text | return false
  let was ← saveState
  try
    let m ← mkFreshExprMVar t
    let (left, _) ← (Elab.runTactic m.mvarId! tac : MetaM _)
    if !left.isEmpty then was.restore; return false
    let v ← instantiateMVars m
    if v.hasMVar || v.hasSorry then was.restore; return false
    addDecl (.thmDecl { name := thm, levelParams := [], type := t, value := v })      -- the kernel checks it
    return true
  catch _ => was.restore; return false

/-- a function opened at a variable of its own. -/
def opened {α : Type} (f : Expr) (k : Expr → String → R α) : R α := do
  let f := f.consumeMData
  match f with
  | .lam n t b _ => bind n t fun x s => k (b.instantiate1 x) s
  | _ => do
    let .forallE n t _ _ ← whnf (← inferType f) | throwError "not a function"
    bind n t fun x s => do k (← whnfCore (mkApp f x)) s

/-- the source of an instance: one of Lean's own gives a sign its ordinary meaning. Another one could give it any meaning, so it is named. -/
def strange (i : Expr) : R (Array Name) := do
  let env ← getEnv
  let cs := i.getUsedConstants.filter fun n => !isLeans env n
  cs.filterM fun n => do
    let some ci := env.find? n | return true
    -- deciding can't change what is decided, and types in an instance say nothing by themselves
    let isDec ← forallTelescopeReducing ci.type fun _ t => return t.isAppOf ``Decidable || t.isSort
    return !isDec && !(ci matches .inductInfo _)

def intLit? (e : Expr) : Option Int :=
  let e := e.consumeMData
  if e.isAppOfArity ``Neg.neg 3 then (-·) <$> (nat e.appArg!)
  else if e.isAppOfArity ``Int.ofNat 1 then nat e.appArg!
  else if e.isAppOfArity ``Int.negSucc 1 then (fun n => -n - 1) <$> nat e.appArg!
  else nat e
where nat (e : Expr) : Option Int :=
  (Int.ofNat ·) <$> (e.rawNatLit? <|> (if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit? else none))

partial def listLit? (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.cons 3 then do return #[e.appFn!.appArg!] ++ (← listLit? e.appArg!)
  else if e.isAppOfArity ``List.nil 1 then some #[] else none

/-! THE RULES. Each has the place of its parts among the arguments that a person writes, and words. `{0}` is such a part, `{1|x}` a
function opened at a variable, whose name is written by `{x}`. A rule holds only for Lean's own definitions. -/
def rules : List (Name × String × String) := [
  (``List.sum, "the sum of {0}", ""),
  (``List.length, "the number of entries in {0}", ""),
  (``String.length, "the number of characters in {0}", ""),
  (``List.countP, "the number of entries {x} of {1} for which {0|x}", ""),
  (``List.count, "how often {0} occurs in {1}", ""),
  (``List.finRange, "the whole numbers from 0 up to but not including {0}", ""),
  (``Fin.succ, "{0} + 1", ""),
  (``String.take, "the first {1} characters of {0}", ""),
  (``String.drop, "{0} without its first {1} characters", ""),
  (``String.Slice.take, "the first {1} characters of {0}", ""),
  (``String.Slice.drop, "{0} without its first {1} characters", ""),
  (``String.Slice.toString, "{0}", ""),
  (``String.Slice.copy, "{0}", ""),
  (``String.trimAscii, "{0} without spaces at its ends", ""),
  (``List.reverse, "{0} in reverse order", ""),
  (``List.eraseDups, "{0} without repeats", ""),
  (``List.flatten, "the lists in {0}, joined into one", ""),
  (``List.range, "the whole numbers from 0 up to but not including {0}", ""),
  (``List.take, "the first {0} entries of {1}", "“The first n entries” are all of them if there are fewer than n."),
  (``List.drop, "{1} without its first {0} entries", ""),
  (``List.map, "the list of {0|x} for each {x} in {1}", ""),
  (``List.filterMap, "the list of what {0|x} gives, if anything, for each {x} in {1}", ""),
  (``List.flatMap, "the lists {0|x} for each {x} in {1}, joined into one", ""),
  (``List.mapIdx, "the list of {0|i,x} for each entry {x} of {1} and its place {i}, counted from 0", ""),
  (``List.filter, "the entries {x} of {1} for which {0|x}", ""),
  (``List.all, "for every {x} in {0}, {1|x}", "“For every entry of a list” is also true when the list is empty."),
  (``List.any, "for at least one {x} in {0}, {1|x}", ""),
  (``List.contains, "{1} is in {0}", ""),
  (``List.isPrefixOf, "{1} begins with {0}", ""),
  (``List.isEmpty, "{0} is empty", ""),
  (``String.isEmpty, "{0} is empty", ""),
  (``List.zip, "{0} and {1} paired entry by entry", "Pairing two lists stops at the end of the shorter one."),
  (``List.zipWith, "the list of {0|a,b} for each {a} of {1} and the {b} at the same place of {2}", "Pairing two lists stops at the end of the shorter one."),
  (``List.zipIdx, "{0} with each entry's place, counted from {1}", ""),
  (``List.foldl, "the last {a}, if {a} begins as {1} and for each {b} of {2} in turn becomes {0|a,b}", ""),
  (``List.foldr, "the last {a}, if {a} begins as {1} and for each {b} of {2}, from the last entry to the first, becomes {0|b,a}", ""),
  (``List.getD, "entry {1} of {0}, counted from 0, or {2} if there is none", ""),
  (``List.headD, "the first entry of {0}, or {1} if there is none", ""),
  (``List.getLastD, "the last entry of {0}, or {1} if there is none", ""),
  (``List.getLast?, "the last entry of {0}, if there is one", ""),
  (``List.head?, "the first entry of {0}, if there is one", ""),
  (``Option.getD, "{0}, or {1} if there is none", ""),
  (``Option.map, "{0|x} where {x} is {1}, if there is one", ""),
  (``Option.some, "{0}", ""),
  (``Option.none, "nothing", ""),
  (``Option.any, "{1} gives something, and for that {x}, {0|x}", ""),
  (``Option.all, "if {1} gives something, then for that {x}, {0|x}", ""),
  (``Option.toList, "the list of {0}, empty if that is nothing", ""),
  (``Except.ok, "no error and {0}", ""),
  (``Except.error, "the error {0}", ""),
  (``Except.toOption, "{0}, or nothing if that is an error", ""),
  (``List.find?, "the first {x} in {1} for which {0|x}, if there is one", ""),
  (``List.findSome?, "the first result that isn't nothing among {0|x} for each {x} in {1}, or nothing", ""),
  (``List.takeWhile, "the entries {x} at the beginning of {1}, up to the first for which it isn't so that {0|x}", ""),
  (``List.dropWhile, "{1} from the first {x} on for which it isn't so that {0|x}", ""),
  (``List.Pairwise, "for every {a} in {1} and every {b} after it, {0|a,b}", ""),
  (``List.Perm, "{0} and {1} have the same entries, each equally often", ""),
  (``List.IsPrefix, "{1} begins with {0}", ""),
  (``List.Subset, "every entry of {0} is in {1}", ""),
  (``List.replicate, "a list of {0} entries that are all {1}", ""),
  (``List.erase, "{0} without the first {1} in it", ""),
  (``List.partition, "the entries {x} of {1} for which {0|x}, and then the others", ""),
  (``String.ofList, "the text made of {0}", ""),
  (``String.intercalate, "the texts in {1}, joined with {0} between them", ""),
  (``String.splitOn, "the pieces of {0} between each {1}", ""),
  (``Bool.toNat, "1 if {0?}, otherwise 0", ""),
  (``Fin.val, "{0}", ""),
  (``id, "{0}", ""),
  (``Option.isSome, "{0} isn't nothing", ""),
  (``Option.isNone, "{0} is nothing", ""),
  (``Prod.fst, "the first part of {0}", ""),
  (``Prod.snd, "the second part of {0}", ""),
  (``Min.min, "the smaller of {0} and {1}", ""),
  (``Max.max, "the larger of {0} and {1}", ""),
  (``Int.natAbs, "the size of {0} without its sign", ""),
  (``Int.toNat, "{0}, or 0 if that is negative", ""),
  (``Nat.log2, "the base-2 logarithm of {0}, rounded down", ""),
  (``Nat.succ, "{0} + 1", ""),
  (``String.toList, "the characters of {0}", ""),
  (``ToString.toString, "{0} written as text", ""),
  (``String.startsWith, "{0} starts with {1}", ""),
  (``Membership.mem, "{1} is in {0}", ""),
  (``List.Nodup, "no entry of {0} occurs twice", ""),
  (``GetElem.getElem, "entry {1} of {0}, counted from 0", ""),
  (``GetElem?.getElem?, "entry {1} of {0}, counted from 0, if there is one", "")]

/-- signs between two parts, with what Lean does that a reader may not expect. The number says how tightly it holds. -/
def signs : List (Name × String × Nat × String × String) := [
  (``HAdd.hAdd, "+", 65, "", ""), (``HMul.hMul, "×", 70, "", ""), (``HPow.hPow, "to the power", 75, "", ""),
  (``HSub.hSub, "−", 65, "Nat", "A difference of numbers that can't be negative is 0 where it would be below 0."),
  (``HDiv.hDiv, "÷", 70, "NatInt", "Divisions of whole numbers are rounded down, and dividing by 0 gives 0."),
  (``HMod.hMod, "modulo", 70, "", "“a modulo b” is what is left over when a is divided by b."),
  (``HAppend.hAppend, "followed by", 65, "", "")]

def relations : List (Name × String × String) := [
  (``Eq, "equals", "doesn't equal"), (``Ne, "doesn't equal", "equals"), (``BEq.beq, "equals", "doesn't equal"), (``bne, "doesn't equal", "equals"),
  (``LT.lt, "is less than", "isn't less than"), (``LE.le, "is at most", "isn't at most"), (``GT.gt, "is more than", "isn't more than"), (``GE.ge, "is at least", "isn't at least"),
  (``HEq, "is of the same type as, and equals,", "isn't the same, in type and value, as"), (``Iff, "exactly when", "")]

/-- how much of a line stands apart from what surrounds it. -/
inductive Tight where | atom | sign (n : Nat) | phrase
  deriving Inhabited

def bracket (need : Bool) (l : Line) : Line := if need then r "(" ++ l ++ r ")" else l

/-- the numbers and texts that a person wrote in an expression. What Lean filled in by itself is left out. -/
partial def literals (env : Environment) : Expr → Array String
  | .lit (.strVal s) => #[s.quote] | .lit (.natVal n) => #[toString n]
  | e@(.app ..) => Id.run do
    let mut out := literals env e.getAppFn
    let mut t : Option Expr := (e.getAppFn.constName?.bind env.find?).map (·.type)
    for a in e.getAppArgs do
      match t with
      | some (.forallE _ _ b i) => t := some b; if !i.isExplicit then continue
      | _ => t := none
      out := out ++ literals env a
    return out
  | .lam _ _ b _ | .forallE _ _ b _ => literals env b
  | .letE _ _ v b _ => literals env v ++ literals env b
  | .mdata _ e | .proj _ _ e => literals env e
  | _ => #[]

def explicitArgs (e : Expr) : MetaM (Array Expr) := do
  let args := e.getAppArgs
  let info ← getFunInfoNArgs e.getAppFn args.size
  let mut out := #[]
  for h : i in [0:args.size] do
    if (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true then out := out.push args[i]
  return out

/-- what an application is told with: what a person writes, and what Lean filled in, unless the rest settles it. -/
def toldArgs (e : Expr) : MetaM (Array Expr) := do
  let args := e.getAppArgs
  let info ← getFunInfoNArgs e.getAppFn args.size
  let mut out := #[]
  for h : i in [0:args.size] do
    let some p := info.paramInfo[i]? | out := out.push args[i]; continue
    if p.binderInfo.isInstImplicit then continue
    if !p.binderInfo.isExplicit then if info.paramInfo.any fun q => q.binderInfo.isExplicit && q.backDeps.contains i then continue
    if ← isProof args[i] then continue
    out := out.push args[i]
  return out

def instArgs (e : Expr) : MetaM (Array Expr) := do
  let args := e.getAppArgs
  let info ← getFunInfoNArgs e.getAppFn args.size
  return (args.zipIdx.filter fun (_, i) => (info.paramInfo[i]?.map (·.binderInfo.isInstImplicit)).getD false).map (·.1)

/-- the structure a value belongs to, if it is one of somebody's own. -/
def ownStructure? (t : Expr) : MetaM (Option Name) := do
  let t ← whnfR t
  let some n := t.getAppFn.constName? | return none
  let env ← getEnv
  return if isStructure env n && !isLeans env n then some n else none

/-- the number of variables in scope that have a field of this name. -/
def withField (f : String) : R Nat := do
  let env ← getEnv
  let mut k := 0
  for (v, _) in (← read).vars do
    if let some s ← ownStructure? (← v.getType) then
      if (getStructureFields env s).any (·.toString == f) then k := k + 1
  return k

mutual

partial def gap (e : Expr) : R (Line × Tight) := do
  modify fun s => { s with gaps := s.gaps + 1 }
  for n in e.getUsedConstants do
    if !isLeans (← getEnv) n && !(← isInstance n) then link n else show' n.toString
  for l in literals (← getEnv) e do show' l
  return (#[.lean (toString (← ppExpr e))], .phrase)

/-- a type in words. -/
partial def type (t : Expr) (many := false) : R Line := do
  let t := t.consumeMData
  let one (a b : String) := r (if many then b else a)
  if t.isProp then return one "a statement" "statements"
  match t with
  | .sort _ => return one "a type" "types"
  | .fvar v => return #[.var (← varName v)]
  | .forallE _ a b _ =>
    if b.hasLooseBVars then return (← gap t).1
    if b.isProp then return one "a condition on " "conditions on " ++ (← type a)
    return one "a rule that gives " "rules that give " ++ (← type b) ++ r " for " ++ (← type a)
  | _ =>
  if t.getAppFn.isMVar then return (← applied t).1
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``Nat, #[] => show' "Nat"; return one "a whole number from 0 on" "whole numbers from 0 on"
  | some ``Int, #[] => show' "Int"; return one "a whole number" "whole numbers"
  | some ``Rat, #[] => show' "Rat"; return one "a fraction" "fractions"
  | some ``PLift, #[p] => show' "PLift"; return one "a proof that " "proofs that " ++ (← statement p)
  | some ``String, #[] => show' "String"; return one "a text" "texts"
  | some ``Bool, #[] => show' "Bool"; return one "yes or no" "yes-or-no values"
  | some ``Char, #[] => show' "Char"; return one "a character" "characters"
  | some ``List, #[a] => show' "List"; return one "a list of " "lists of " ++ (← type a true)
  | some ``Fin, #[n] => show' "Fin"; return one "a whole number from 0 up to but not including " "whole numbers from 0 up to but not including " ++ (← atom n)
  | some ``Unit, #[] => show' "Unit"; return one "nothing of interest" "things of no interest"
  | some ``Except, #[a, b] => show' "Except"; return one "an error, " "values that are an error, " ++ (← type a) ++ r ", or " ++ (← type b)
  | some ``Option, #[a] => show' "Option"; return one "nothing or " "values that are nothing or " ++ (← type a)
  | some ``Prod, #[_, _] =>
    let ps ← parts t
    if ps.all (· == ps[0]!) then return one (if ps.size == 2 then "a pair of " else s!"a row of {ps.size} ") (if ps.size == 2 then "pairs of " else s!"rows of {ps.size} ") ++ (← type ps[0]! true)
    return one s!"a row of {ps.size}: " s!"rows of {ps.size}: " ++ sep "; " (← ps.mapM type)
  | some n, args =>
    if isLeans (← getEnv) n then return (← gap t).1
    let l ← own n
    let mut out := (if many then #[] else r "one ") ++ l
    for (a, i) in args.zipIdx do
      let isType ← (try let t ← whnfR (← inferType a); pure t.isSort catch _ => pure false)
      out := out ++ r (if i == 0 then " of " else " and ") ++ (← if isType && !a.isFVar then type a else atom a)
    return out
  | _, _ => return (← gap t).1
where
  parts (t : Expr) : R (Array Expr) := do
    if t.isAppOfArity ``Prod 2 then show' "Prod"; return #[t.appFn!.appArg!] ++ (← parts t.appArg!) else return #[t]

partial def sep (s : String) (ls : Array Line) : Line := Id.run do
  let mut out := #[]
  for h : i in [0:ls.size] do out := (if i == 0 then out else out ++ r s) ++ ls[i]
  return out

partial def varName (v : FVarId) : R String := do
  return ((← read).vars.lookup v).getD (toString (← v.getUserName))

/-- a term in brackets unless it stands by itself. -/
partial def atom (e : Expr) : R Line := do
  let (l, t) ← term e
  return bracket (t matches .phrase || t matches .sign _) l
partial def plain (e : Expr) : R Line := return (← term e).1

/-- the places of a term that is one of Lean's rows: `x.2.1` is the second of three. -/
partial def place? (e : Expr) : MetaM (Option (Expr × Nat × Nat)) := do
  -- `x.2.2` of a row with n parts: go down to what isn't a part, counting
  let rec down (e : Expr) (path : List Bool) : Expr × List Bool :=
    if e.isAppOfArity ``Prod.fst 3 then down e.appArg! (true :: path)
    else if e.isAppOfArity ``Prod.snd 3 then down e.appArg! (false :: path)
    else match e with | .proj ``Prod i b => down b ((i == 0) :: path) | _ => (e, path)
  let (base, path) := down e []
  if path.isEmpty then return none
  let size := fun (t : Expr) => Id.run do
    let mut t := t; let mut k := 1
    while t.isAppOfArity ``Prod 2 do t := t.appArg!; k := k + 1
    return k
  let n := size (← whnfR (← inferType base))
  let firsts := path.filter (· == true)
  match path.reverse with
  | true :: rest => if firsts.length == 1 then return some (base, rest.length + 1, n) else return none
  | rest => if firsts.isEmpty && rest.length + 1 == n then return some (base, n, n) else return none

partial def term (e : Expr) : R (Line × Tight) := do
  let e := e.consumeMData
  modify fun s => { s with steps := s.steps + 1 }
  let env ← getEnv
  if let some i := intLit? e then
    for l in literals (← getEnv) e do show' l
    return (#[.value (if i < 0 then s!"−{i.natAbs}" else toString i)], .atom)
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let a := e.getAppArgs
    if let (some m, some k) := (intLit? a[2]!, intLit? a[4]!) then
      if a[3]!.isConstOf ``true && a[0]!.isConstOf ``Rat then
        for l in literals env e do show' l
        let ds := toString m.toNat
        let ds := "".pushn '0' (k.toNat + 1 - ds.length) ++ ds
        return (#[.value s!"{ds.dropEnd k.toNat}.{ds.takeEnd k.toNat}"], .atom)
  if e.isConstOf ``Unit.unit || e.isConstOf ``PUnit.unit then return (r "nothing of interest", .atom)
  if let .lit (.strVal s) := e then show' s.quote; return (#[.value s!"“{s}”"], .atom)
  if e.isAppOfArity ``List.cons 3 && (listLit? e).isNone then
    return (r "the list that begins with " ++ (← atom e.appFn!.appArg!) ++ r " and goes on with " ++ (← atom e.appArg!), .phrase)
  if e.isAppOfArity ``Int.negSucc 1 && (intLit? e).isNone then return (r "−(" ++ (← plain e.appArg!) ++ r " + 1)", .atom)
  if let some xs := listLit? e then
    if xs.isEmpty then return (r "the empty list", .atom)
    return (r "[" ++ sep ", " (← xs.mapM plain) ++ r "]", .atom)
  if e.isAppOfArity ``Prod.mk 4 then
    let rec all (e : Expr) : Array Expr := if e.isAppOfArity ``Prod.mk 4 then #[e.appFn!.appArg!] ++ all e.appArg! else #[e]
    return (r "(" ++ sep ", " (← (all e).mapM plain) ++ r ")", .atom)
  if let some (b, i, n) ← place? e then
    let nth := ["first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth"][i - 1]?.getD s!"{i}th"
    let _ := n
    return (r s!"the {nth} part of " ++ (← atom b), .phrase)
  match e with
  | .fvar v => return (#[.var (← varName v)], .atom)
  | .lam .. =>
    let e' := e.eta
    if !e'.isLambda then return ← term e'
    opened e fun b x => do return (r "the rule that turns " ++ #[.var x] ++ r " into " ++ (← plain b), .phrase)
  | .letE n t v b _ =>
    let v ← plain v
    bind n t fun x s => do return ((← plain (b.instantiate1 x)) ++ r ", where " ++ #[.var s] ++ r " is " ++ v, .phrase)
  | .proj s i b =>
    let some f := (getStructureFields env s)[i]? | gap e
    field (s ++ f) b
  | _ =>
  let t ← whnfR (← inferType e)
  if t.isProp then return (← statement e, .phrase)
  if t.isSort then return (← type e, .phrase)
  if e.getAppFn.isMVar then return ← applied e
  if let some m ← matchMatcherApp? e then return ← cases m
  let .const f _ := e.getAppFn | applied e
  if t.isConstOf ``Bool then
    if f == ``true then return (r "yes", .atom)
    if f == ``false then return (r "no", .atom)
    if let some l ← yes? e true then return (r "whether " ++ l, .phrase)
  if (f == ``ite || f == ``dite || f == ``cond) && e.getAppNumArgs ≥ 4 then
    let a := e.getAppArgs
    if f == ``cond then return ((← plain a[2]!) ++ r " if " ++ (← truth a[1]! true) ++ r ", otherwise " ++ (← plain a[3]!), .phrase)
    if f == ``ite then return ((← plain a[3]!) ++ r " if " ++ (← statement a[1]!) ++ r ", otherwise " ++ (← plain a[4]!), .phrase)
  if (f == ``Nat.cast || f == ``IntCast.intCast || f == ``Int.ofNat) && e.appArg!.isApp || f == ``Nat.cast || f == ``Int.ofNat then
    if (← instArgs e).all fun i => i.getUsedConstants.all (isLeans env) then return ← term e.appArg!
  -- a number below n, written out
  if t.isAppOfArity ``Fin 1 && e.isAppOfArity ``OfNat.ofNat 3 then
    for l in literals env e do show' l
    return (#[.value (toString (← ppExpr e))], .atom)
  if f == ``Neg.neg && e.getAppNumArgs == 3 then return (r "−" ++ (← atom e.appArg!), .sign 75)
  if let some (_, s, k, types, why) := signs.find? (·.1 == f) then
    if e.getAppNumArgs == 6 then
      let a := e.getAppArgs
      if (← strange a[3]!).isEmpty then
        let ty := (← whnfR a[0]!).constName?.getD .anonymous
        if f == ``HDiv.hDiv && ty == ``Rat then note "Dividing by 0 gives 0."
        if why != "" && (types == "" || (types.splitOn ty.toString).length > 1) then note why
        let wordy := s.any Char.isAlpha
        let side (e : Expr) (right : Bool) : R Line := do
          let (l, t) ← term e
          return bracket (match t with | .atom => false | .sign n => wordy || n < k || (right && n ≤ k) | .phrase => true) l
        return ((← side a[4]! false) ++ r s!" {s} " ++ (← side a[5]! true), if wordy then .phrase else .sign k)
  if let some i ← getProjectionFnInfo? f then
    let a := e.getAppArgs
    if a.size == i.numParams + 1 && !i.fromClass then return ← field f a.back!
    if a.size > i.numParams + 1 && !i.fromClass then return ← applied e
  if let some (l, s) ← ruled e f then
    for c in ← (← instArgs e).flatMapM strange do link c; note s!"How things are compared or written here is set by the project's own {c}."
    return (l, s)
  if let some (.ctorInfo c) := env.find? f then
    if !isLeans env f then return ← made e c
  if isLeans env f then gap e else applied e

/-- a field of something. Where only one thing in scope has such a field, its name is enough. -/
partial def field (f : Name) (b : Expr) (short := true) : R (Line × Tight) := do
  let s := match f with | .str _ s => s | _ => f.toString
  show' f.toString
  let l : Line := #[.name (spaced s) f.getPrefix]
  link f.getPrefix
  if short && b.consumeMData.isFVar then
    if (← withField s) == 1 && !(← read).vars.any (·.2 == s) then return (l, .atom)
  return (l ++ r " of " ++ (← atom b), .phrase)

/-- something put together by one of somebody's own ways to make it. -/
partial def made (e : Expr) (c : ConstructorVal) : R (Line × Tight) := do
  let env ← getEnv
  let args := e.getAppArgs.extract c.numParams e.getAppNumArgs
  show' c.name.toString
  link c.induct
  if isStructure env c.induct then
    let fs := getStructureFields env c.induct
    let head : Line := r "a " ++ #[.name (spaced (c.induct.getString!)) c.induct]
    let parts ← (args.zipIdx.mapM fun (a, i) => do return #[.name (spaced ((fs[i]?.getD `x).toString)) c.induct] ++ r " " ++ (← atom a))
    return (head ++ r " with " ++ sep ", " parts, .phrase)
  let head : Line := #[.name (spaced (c.name.getString!)) c.induct]
  if args.isEmpty then return (head, .atom)
  return (head ++ r " of " ++ sep " and " (← args.mapM atom), .phrase)

/-- one of somebody's own definitions, or a variable, applied to what it takes. -/
partial def applied (e : Expr) : R (Line × Tight) := do
  let f := e.getAppFn
  for c in ← (← instArgs e).flatMapM strange do link c
  let head ← match f with
    | .const n _ =>
      if isLeans (← getEnv) n then return ← gap e
      if (← getProjectionFnInfo? n).isSome then
        let i := (← getProjectionFnInfo? n).get!
        if i.fromClass then return ← gap e
        let (l, _) ← field n e.getAppArgs[i.numParams]! false
        let more := e.getAppArgs.extract (i.numParams + 1) e.getAppNumArgs
        return (l ++ r " for " ++ sep " and " (← more.mapM atom), .phrase)
      own n
    | .fvar v => pure #[.var (← varName v)]
    | .mvar v =>
      let some p := (← read).parts.find? (·.hole == v) | return ← gap e
      let args ← e.getAppArgs.mapM atom
      return (#[.name (spaced p.field.getString!) p.field] ++ (if args.isEmpty then #[] else r " for " ++ sep " and " args), .phrase)
    | _ => return ← gap e
  let args ← toldArgs e
  if let .const f _ := f then
    if args.size == 2 && args[1]!.isLambda then
      if ← handsOn f then
        note s!"{f.getString!} only hands on what it is given, so it isn't shown. Lean proved that."
        if args[0]!.consumeMData.isFVar then return ← term (args[1]!.beta #[args[0]!])
        let v ← plain args[0]!
        return ← opened args[1]! fun b s => do return ((← plain b) ++ r ", where " ++ #[.var s] ++ r " is " ++ v, .phrase)
  if args.isEmpty then return (head, .atom)
  return (head ++ r " of " ++ sep " and " (← args.mapM atom), .phrase)

/-- a rule of the list, if one fits. -/
partial def ruled (e : Expr) (f : Name) : R (Option (Line × Tight)) := do
  let some (_, text, why) := rules.find? (·.1 == f) | return none
  let args ← explicitArgs e
  let mut names : List (String × String) := []
  let mut done : List (String × Line) := []
  let pieces := text.splitOn "{" |>.zipIdx
  -- functions first, since their variables may be named before them
  for (p, i) in pieces do
    if i == 0 then continue
    let key := (p.splitOn "}")[0]!
    match key.splitOn "|" with
    | [n, xs] =>
      let some a := args[n.toNat!]? | return none
      let xs := xs.splitOn ","
      let (ns, l) ← over a xs.length #[]
      names := names ++ xs.zip ns.toList
      done := (key, l) :: done
    | _ => if key.endsWith "?" then
        if let some a := args[(key.dropEnd 1).toString.toNat!]? then done := (key, ← truth a true) :: done
      if key.all Char.isDigit then
        let some a := args[key.toNat!]? | return none
        done := (key, ← atom a) :: done
  if why != "" then note why
  show' f.toString
  let mut out := #[]
  for (p, i) in pieces do
    if i == 0 then out := out ++ (if p == "" then #[] else r p); continue
    let [key, rest] := p.splitOn "}" | return none
    out := out ++ (match done.lookup key with | some l => l | none => #[.var ((names.lookup key).getD key)]) ++ (if rest == "" then #[] else r rest)
  return some (out, if text == "{0}" then .atom else .phrase)
where
  over (f : Expr) (k : Nat) (ns : Array String) : R (Array String × Line) := do
    if k == 0 then
      if (← whnfR (← inferType f)).isConstOf ``Bool then return (ns, bracket (← compound f) (← truth f true))
      return (ns, ← atom f)
    opened f fun b x => over b (k - 1) (ns.push x)
  compound (_ : Expr) : R Bool := return false

/-- a choice by cases. -/
partial def cases (m : MatcherApp) : R (Line × Tight) := do
  let ds ← m.discrs.mapM atom
  let alts ← branches m fun pats body => do return r "if it is " ++ sep " and " pats ++ r ": " ++ (← atom body)
  return (r "by cases of " ++ sep " and " ds ++ r " {" ++ sep "; " alts ++ r "}", .phrase)

/-- each branch of a choice by cases, with the patterns that lead to it. -/
partial def branches {α : Type} (m : MatcherApp) (k : Array Line → Expr → R α) : R (Array α) := do
  show' m.matcherName.toString
  let f := mkAppN (mkConst m.matcherName m.matcherLevels.toList) (m.params ++ #[m.motive] ++ m.discrs)
  let mut t ← inferType f
  let mut out := #[]
  for a in m.alts do
    let .forallE _ d b _ ← whnfCore t | throwError "no branch"
    out := out.push (← go d a k)
    t := b
  return out
where
  go (d a : Expr) (k : Array Line → Expr → R α) : R α := do
    match d.consumeMData with
    | .forallE n t b _ =>
      if t.isConstOf ``Unit && !b.hasLooseBVars then
        return ← go b (← whnfCore (mkApp a (mkConst ``Unit.unit))) k
      let n := match a with | .lam n .. => n | _ => n
      bind n t fun x _ => do go (b.instantiate1 x) (a.beta #[x]) k
    | d =>
      let pats ← (← d.getAppArgs.filterM fun p => return !(← isProof p)).mapM pattern
      k pats a
  pattern (p : Expr) : R Line := do
    let p := p.consumeMData
    if p.isAppOfArity ``List.cons 3 && (listLit? p).isNone then
      return r "a list that begins with " ++ (← atom p.appFn!.appArg!) ++ r " and goes on with " ++ (← atom p.appArg!)
    if p.isConstOf ``Option.none || p.isAppOfArity ``Option.none 1 then return r "nothing"
    if p.isFVar then return r "anything else, called " ++ (← atom p)
    atom p

/-- whether a yes-or-no value is yes (or no), as a statement. -/
partial def yes? (e : Expr) (yes : Bool) : R (Option Line) := do
  let e := e.consumeMData
  let .const f _ := e.getAppFn | return none
  let a := e.getAppArgs
  match f with
  | ``not => if a.size == 1 then return some (← truth a[0]! !yes) else return none
  | ``and | ``or =>
    if a.size != 2 then return none
    if !yes then return some (r "it isn't so that (" ++ (← truth e true) ++ r ")")
    return some (← joined (if f == ``and then " and " else " or ") f (← flat f e) fun x => truth x true)
  | ``Decidable.decide => if yes then return some (← statement a[0]!) else return some (← denied a[0]!)
  | ``BEq.beq | ``bne => return ← related e f yes
  | _ =>
    if let some (_, text, _) := rules.find? (·.1 == f) then
      let some (l, _) ← ruled e f | return none
      if yes then return some l
      if (text.splitOn "for ").length > 1 || f == ``Option.isSome then return some (r "it isn't so that " ++ bracket true l)
      return some (r "it isn't so that " ++ l)
    return none
where flat (f : Name) (e : Expr) : R (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity f 2 then show' f.toString; return (← flat f e.appFn!.appArg!) ++ (← flat f e.appArg!) else return #[e]

partial def truth (e : Expr) (yes : Bool) : R Line := do
  modify fun s => { s with steps := s.steps + 1 }
  if let some l ← yes? e yes then return l
  return (← atom e) ++ r (if yes then " is yes" else " is no")

/-- parts joined by one word. Those that have words of their own between them stand in brackets. -/
partial def joined (w : String) (_ : Name) (xs : Array Expr) (f : Expr → R Line) : R Line := do
  return sep w (← xs.mapM fun x => do
    let l ← f x
    let loose := l.any fun | .rule s => [" and ", " or ", "if ", ", then ", "for every ", "for at least one ", " exactly when ", "there is a "].any fun k => (s.splitOn k).length > 1 | _ => false
    return bracket loose l)

/-- a relation between two things. -/
partial def related (e : Expr) (f : Name) (yes : Bool) : R (Option Line) := do
  let some (_, pos, neg) := relations.find? (·.1 == f) | return none
  let a := e.getAppArgs
  if a.size < 2 then return none
  let (x, y) := if f == ``HEq then (a[1]!, a[3]!) else (a[a.size - 2]!, a[a.size - 1]!)
  let ins := (← instArgs e)
  let odd ← ins.flatMapM strange
  if !odd.isEmpty then
    for c in odd do link c
    note s!"How things are compared here is set by the project's own {", ".intercalate (odd.toList.map toString)}."
  show' f.toString
  -- `b = true` is the statement that b says
  if f == ``Eq then
    if y.isConstOf ``true then return some (← truth x yes)
    if y.isConstOf ``false then return some (← truth x !yes)
    if let some t := e.getAppArgs[0]? then
      if t.isProp then return some ((← statement x) ++ r " exactly when " ++ (← statement y))
  if f == ``Iff then
    let l := bracket true (← statement x) ++ r " exactly when " ++ bracket true (← statement y)
    return some (if yes then l else r "it isn't so that " ++ bracket true l)
  -- `0 < x` reads better from the other side
  let (x, y, pos, neg) := if (intLit? x).isSome && (intLit? y).isNone then match f with
    | ``LT.lt => (y, x, "is more than", "isn't more than") | ``LE.le => (y, x, "is at least", "isn't at least") | _ => (x, y, pos, neg)
    else (x, y, pos, neg)
  let side (e : Expr) : R Line := do let (l, t) ← term e; return bracket (t matches .phrase && !(e.consumeMData.getAppFn.isConst && !(l.any fun | .rule s => (s.splitOn " is ").length > 1 || (s.splitOn ", ").length > 1 | _ => false))) l
  return some ((← side x) ++ r s!" {if yes then pos else neg} " ++ (← side y))

/-- a statement turned round. -/
partial def denied (e : Expr) : R Line := do
  let e := e.consumeMData
  if let .const f _ := e.getAppFn then
    if f == ``Not then return ← statement e.appArg!
    if f != ``Iff then if let some l ← related e f false then return l
  if ← isOwn e then return ← holds e false
  return r "it isn't so that " ++ bracket true (← statement e)

/-- somebody's own statement about some things: that it holds, or doesn't. -/
partial def holds (e : Expr) (yes : Bool) : R Line := do
  let (l, _) ← applied e
  let w := if yes then " holds" else " doesn't hold"
  -- the words of `applied` are a name, then "of" or "for", then the rest
  match (l[1]? : Option Piece) with
  | some (.rule s) => if s == " of " || s == " for " then return l.extract 0 1 ++ r s!"{w} for " ++ l.extract 2 l.size else return bracket true l ++ r w
  | _ => return l ++ r w

/-- whether a statement is somebody's own, or a part of a wrapper. -/
partial def isOwn (e : Expr) : R Bool := do
  let f := e.consumeMData.getAppFn
  match f with
  | .mvar _ | .fvar _ => return true
  | .const n _ => return !isLeans (← getEnv) n && (← getProjectionFnInfo? n).isNone
  | _ => return false

/-- a statement in one line. -/
partial def statement (e : Expr) : R Line := do
  let e := e.consumeMData
  modify fun s => { s with steps := s.steps + 1 }
  match e with
  | .forallE n t b _ =>
    if ← isProp t then
      let p ← statement t
      let q ← bind n t fun x _ => statement (b.instantiate1 x)
      return r "if " ++ bracket (loose p) p ++ r ", then " ++ bracket (loose q) q
    let ty ← type t
    bind n t fun x s => do
      -- `∀ x ∈ l, p`
      let b := b.instantiate1 x
      if let .forallE m mem c _ := b then
        if mem.isAppOfArity ``Membership.mem 5 && mem.getAppArgs[4]! == x then
          show' (toString ``Membership.mem)
          note "“For every entry of a list” is also true when the list is empty."
          let l ← atom mem.getAppArgs[3]!
          let c ← bind m mem fun h _ => statement (c.instantiate1 h)
          return r "for every " ++ #[.var s] ++ r " in " ++ l ++ r ", " ++ c
      return r "for every " ++ #[.var s] ++ r ", " ++ ty ++ r ": " ++ (← statement b)
  | .letE n t v b _ =>
    let v ← plain v
    bind n t fun x s => do return (← statement (b.instantiate1 x)) ++ r ", where " ++ #[.var s] ++ r " is " ++ v
  | .lam .. => return ← atom e
  | _ =>
  if let some m ← matchMatcherApp? e then return (← cases m).1
  if ← isOwn e then return ← holds e true
  let .const f _ := e.getAppFn | return (← applied e).1
  let a := e.getAppArgs
  match f with
  | ``True => return r "nothing is asked (always true)"
  | ``False => return r "never (always false)"
  | ``And | ``Or => if a.size == 2 then show' f.toString; return ← joined (if f == ``And then " and " else " or ") f (flat f e) statement
  | ``Not => if a.size == 1 then show' f.toString; return ← denied a[0]!
  | ``Exists => if a.size == 2 then
      show' f.toString
      return ← opened a[1]! fun b x => do return r "there is a " ++ #[.var x] ++ r ", " ++ (← type a[0]!) ++ r ", for which " ++ (← statement b)
  | ``ite => if a.size == 5 then return r "if " ++ (← statement a[1]!) ++ r ", then " ++ (← statement a[3]!) ++ r ", otherwise " ++ (← statement a[4]!)
  | _ => pure ()
  if let some l ← related e f true then return l
  if let some (l, _) ← ruled e f then return l
  if isLeans (← getEnv) f then return (← gap e).1
  if let some i ← getProjectionFnInfo? f then
    if a.size > i.numParams && !i.fromClass then
      let more := a.extract (i.numParams + 1) a.size
      let (l, _) ← field f a[i.numParams]! more.isEmpty
      return l ++ r (if more.isEmpty then " holds" else " holds for ") ++ sep " and " (← more.mapM atom)
  return (← applied e).1 ++ r " holds"
where
  flat (f : Name) (e : Expr) : Array Expr := let e := e.consumeMData; if e.isAppOfArity f 2 then flat f e.appFn!.appArg! ++ flat f e.appArg! else #[e]
  loose (l : Line) : Bool := l.any fun | .rule s => ["if ", ", then "].any fun k => (s.splitOn k).length > 1 | _ => false
end

def small (l : Line) : Bool := (l.foldl (fun n p => n + (match p with | .rule s | .value s | .var s | .name s _ | .lean s => s.length)) 0) < 110

/-- a statement as lines, each part on its own. Short ones stay in one line. -/
partial def outline (e : Expr) (lead : Line := #[]) : R (Array Block) := do
  if let .mdata m e' := e then if m.contains `settled then return #[.mk (r "always true, as Lean worked out: " ++ (← statement e')) #[]]
  let e := e.consumeMData
  let one : R (Array Block) := return #[.mk (lead ++ (← statement e)) #[]]
  match e with
  | .forallE _ t b _ =>
    if ← isProp t then
      -- what has to be so, then what follows
      let rec split (e : Expr) (hs : Array Expr) (k : Array Expr → Expr → R (Array Block)) : R (Array Block) := do
        match e with
        | .forallE n t b _ => if ← isProp t then bind n t fun h _ => split (b.instantiate1 h) (hs.push t) k else k hs e
        | _ => k hs e
      return ← split e #[] fun hs c => do
        let ifs ← (hs.flatMap (parts ``And)).flatMapM (outline ·)
        show' (toString ``And)
        let thens ← (parts ``And c).flatMapM (outline ·)
        if ifs.size == 1 && thens.size == 1 && (ifs[0]! matches .mk _ #[]) && (thens[0]! matches .mk _ #[]) then
          let .mk i _ := ifs[0]!; let .mk t _ := thens[0]!
          if small (i ++ t) then return #[.mk (lead ++ r "if " ++ i ++ r ", then " ++ t) #[]]
        let under (w : String) (bs : Array Block) : Block := match bs with
          | #[.mk l b] => .mk (r w ++ l) b
          | _ => .mk (r (w ++ "all of this is so:")) bs
        let .mk i below := under "if " ifs
        return #[.mk (lead ++ i) below, under "then " thens]
    if overList b then return ← one
    return ← group e #[] #[] fun named b => do
      let below ← outline b
      let head := lead ++ r "for every " ++ named ++ r ":"
      if let #[.mk l b] := below then if !b.isEmpty || small (head ++ l) then return #[.mk (head ++ r " " ++ l) b]
      return #[.mk head below]
  | .letE n t v b _ =>
    let v ← plain v
    bind n t fun x s => do return #[.mk (lead ++ r "let " ++ #[.var s] ++ r " be " ++ v) #[]] ++ (← outline (b.instantiate1 x))
  | _ =>
  if let some m ← matchMatcherApp? e then
    let ds ← m.discrs.mapM atom
    let bs ← branches m fun pats body => do return Block.mk (r "if it is " ++ sep " and " pats ++ r ":") (← outline body)
    return #[.mk (lead ++ r "by cases of " ++ sep " and " ds ++ r ":") bs]
  if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    let f := e.getAppFn.constName!
    show' f.toString
    let l ← statement e
    if small (lead ++ l) then return #[.mk (lead ++ l) #[]]
    return #[.mk (lead ++ r (if f == ``And then "all of this is so:" else "at least one of these is so:")) (← (parts f e).flatMapM (outline ·))]
  if e.isAppOfArity ``Exists 2 then
    show' (toString ``Exists)
    return ← opened e.appArg! fun b x => do
      let head := lead ++ r "there is a " ++ #[.var x] ++ r ", " ++ (← type e.appFn!.appArg!) ++ r ", for which"
      let below ← outline b
      if let #[.mk l b] := below then return #[.mk (head ++ r " " ++ l) b]
      return #[.mk (head ++ r ":") below]
  if e.isAppOfArity ``Eq 3 && e.appArg!.isConstOf ``true then
    show' (toString ``Eq)
    return ← yeses e.appFn!.appArg! lead
  one
where
  overList (b : Expr) : Bool := match b with
    | .forallE _ mem _ _ => mem.isAppOfArity ``Membership.mem 5 && mem.getAppArgs[4]! == .bvar 0
    | _ => false
  /-- variables that are taken one after the other, those of one type together. -/
  group {α : Type} (e : Expr) (same : Array (Expr × String)) (done : Array Line) (k : Line → Expr → R α) : R α := do
    let close : R (Array Line) := do
      let some (t, _) := same[0]? | return done
      let l ← type t (same.size > 1)
      return done.push (sep ", " (same.map fun (_, s) => #[.var s]) ++ r " (" ++ l ++ r ")")
    let .forallE n t b _ := e | k (sep ", " (← close)) e
    if (← isProp t) || overList b then return ← k (sep ", " (← close)) e
    let (same', done') ← if same.isEmpty || same[0]!.1 == t then pure (same, done) else pure (#[], ← close)
    bind n t fun x s => group (b.instantiate1 x) (same'.push (t, s)) done' k
  parts (f : Name) (e : Expr) : Array Expr := if e.isAppOfArity f 2 then parts f e.appFn!.appArg! ++ parts f e.appArg! else #[e]
  yeses (e : Expr) (lead : Line) : R (Array Block) := do
    let e := e.consumeMData
    let l ← truth e true
    if small l then return #[.mk (lead ++ l) #[]]
    for (f, w) in [(``and, "all of this is so:"), (``or, "at least one of these is so:")] do
      if e.isAppOfArity f 2 then return #[.mk (lead ++ r w) (← (parts f e).flatMapM (yeses · #[]))]
    return #[.mk (lead ++ l) #[]]

/-- what a definition gives, as lines: names for what comes first, then the result. -/
partial def body (e : Expr) : R (Array Block) := do
  let e := e.consumeMData
  let t ← whnfR (← inferType e)
  if t.isProp then return ← outline e
  if t.isConstOf ``Bool then return ← outline (← mkEq e (mkConst ``true)) (r "yes if ")
  match e with
  | .letE n t v b _ =>
    let v ← plain v
    return ← bind n t fun x s => do return #[.mk (r "let " ++ #[.var s] ++ r " be " ++ v) #[]] ++ (← body (b.instantiate1 x))
  | _ => pure ()
  if let some m ← matchMatcherApp? e then
    let ds ← m.discrs.mapM atom
    let bs ← branches m fun pats b => do return Block.mk (r "if it is " ++ sep " and " pats ++ r ":") (← body b)
    return #[.mk (r "by cases of " ++ sep " and " ds ++ r ":") bs]
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return #[.mk (r "if " ++ (← statement a[1]!) ++ r ":") (← body a[3]!), .mk (r "otherwise:") (← body a[4]!)]
  -- `f a b fun x => ...`: f hands something on to the rest
  if let .const f _ := e.getAppFn then
    if !isLeans (← getEnv) f then
      let args ← explicitArgs e
      if let some last := args.back? then
        if last.isLambda && args.size == 2 then
          if ← handsOn f then
            show' f.toString
            note s!"{f.getString!} only hands on what it is given, so it isn't shown. Lean proved that."
            let .lam n t b _ := last | unreachable!
            let x := args[0]!.consumeMData
            if x.isFVar then return ← body (b.instantiate1 x)
            let v ← plain x
            return ← bind n t fun x s => do return #[.mk (r "let " ++ #[.var s] ++ r " be " ++ v) #[]] ++ (← body (b.instantiate1 x))
        if last.isLambda then
          let head ← own f
          let front ← (← args.pop.filterM fun a => return !(← isProof a)).mapM atom
          return ← lambdaTelescopeNames last #[] fun xs b => do
            return #[.mk (head ++ (if front.isEmpty then #[] else r " of " ++ sep " and " front) ++ r " hands on " ++ sep " and " (xs.map fun x => #[.var x]) ++ r ", and then:") #[]] ++ (← body b)
  return #[.mk (← plain e) #[]]
where
  lambdaTelescopeNames (e : Expr) (xs : Array String) (k : Array String → Expr → R (Array Block)) : R (Array Block) := do
    match e.consumeMData with
    | .lam n t b _ => bind n t fun x s => lambdaTelescopeNames (b.instantiate1 x) (xs.push s) k
    | e => k xs e

/-! OPENING THE WRAPPERS. A challenge is often a few words around something that holds the parts, such as `turnsInBacteria.Holds`. -/

/-- a structure with a rule or a type among its fields: something whose parts a statement takes out and uses. -/
def isBundle (t : Expr) : MetaM Bool := do
  let some s ← ownStructure? t | return false
  let some (.ctorInfo c) := (← getEnv).find? (getStructureCtor (← getEnv) s).name | return false
  forallTelescope c.type fun xs _ => xs.anyM fun x => do let t ← inferType x; return t.isSort && !t.isProp || (t.isForall && !(← isProp t))

partial def openUp (e : Expr) (parts : IO.Ref (Array Part)) (through : IO.Ref (Array Name)) : MetaM Expr := do
  let env ← getEnv
  transform e (pre := fun e => do
    match e with
    | .proj _ i b => if let some (b, _) ← value? b then return .visit ((b.getAppArgs)[i + numParams env b]!) else return .continue
    | _ =>
    let .const f ls := e.getAppFn | if e.isHeadBetaTarget then return .visit e.headBeta else return .continue
    let args := e.getAppArgs
    if let some i ← getProjectionFnInfo? f then
      if !i.fromClass && args.size > i.numParams then
        if let some (b, whole) ← value? args[i.numParams]! then
          if let some n := whole.getAppFn.constName? then went n
          let v := b.getAppArgs[i.numParams + i.i]!
          let more := args.extract (i.numParams + 1) args.size
          if let some n := whole.constName? then if v.isLambda then
            return .visit (mkAppN (← standIn f n v) more)
          return .visit ((mkAppN v more).headBeta)
      return .continue
    if let some m ← matchMatcherApp? e then
      if m.discrs.any fun d => (env.find? (d.getAppFn.constName?.getD .anonymous)) matches some (.ctorInfo _) then
        if let .reduced e ← reduceMatcher? e then return .visit e
    if isLeans env f then return .continue
    let some (.defnInfo d) := env.find? f | return .continue
    if d.type.isAppOf `Organum.Record then return .continue
    if ← args.anyM fun a => do return (← isBundle (← inferType a)) && (← value? a).isSome then
      went f
      return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta args)
    return .continue)
where
  /-- what was opened is told too, so that a reader can look at it as it stands. -/
  went (n : Name) : MetaM Unit := through.modify fun a => if a.contains n then a else a.push n
  /-- a name for a rule that a wrapper holds, so that it is told once and named wherever it is used. -/
  standIn (f whole : Name) (v : Expr) : MetaM Expr := do
    if let some p := (← parts.get).find? (fun p => p.field == f && p.whole == whole) then return .mvar p.hole
    let v ← openUp v parts through
    let m ← mkFreshExprMVarAt {} {} (← inferType v) .syntheticOpaque      -- it depends on no variable
    parts.modify (·.push ⟨f, whole, m.mvarId!, v⟩)
    return m
  numParams (env : Environment) (b : Expr) : Nat := match env.find? b.getAppFn.constName! with | some (.ctorInfo c) => c.numParams | _ => 0
  value? (b : Expr) : MetaM (Option (Expr × Expr)) := do
    if !(← isBundle (← inferType b)) then return none
    let whole := b
    let b ← whnfR b
    let b ← match b with | .const .. | .app .. => do pure ((← unfoldDefinition? b).getD b) | _ => pure b
    return if (← getEnv).find? (b.getAppFn.constName?.getD .anonymous) matches some (.ctorInfo _) then some (b, whole) else none

/-- lists that are written out, taken apart: what holds for every entry of [a, b] is said of a and of b. -/
def takeApart (e : Expr) : MetaM (Expr × Expr) := do
  let mut s : SimpTheorems := {}
  for n in [``List.forall_mem_singleton, ``List.forall_mem_cons] do s ← s.addConst n
  let ctx ← Simp.mkContext { ground := false, decide := false, arith := false, autoUnfold := false } (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  return (r.expr, ← r.getProof)

/-- marks the parts of a statement that are true whatever the answer is, where Lean sees it by counting. -/
partial def settle (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``And 2 then return mkAnd (← settle e.appFn!.appArg!) (← settle e.appArg!)
  if e.hasFVar || e.hasMVar || !(e.isAppOfArity ``LE.le 4) then return e
  let rec count (e : Expr) : Option Nat :=
    if e.isAppOfArity ``List.length 2 then (·.size) <$> listLit? e.appArg! else Int.toNat <$> intLit? e
  let some a := count e.appFn!.appArg! | return e
  let some b := count e.appArg! | return e
  let yes ← try let d ← mkDecide e; isDefEq d (mkConst ``true) catch _ => pure false
  return if a ≤ b && yes then .mdata (KVMap.empty.insert `settled true) e else e

/-- asks the kernel whether `a = b` by this proof. -/
def kernelSays (a b p : Expr) : MetaM Bool := do
  let env ← getEnv
  let t ← mkEq a b
  if t.hasFVar || t.hasMVar || p.hasMVar || p.hasFVar then return false
  let ls := (collectLevelParams {} t).params.toList
  let d := Declaration.thmDecl { name := `Organum.Words.same, levelParams := ls, type := t, value := p }
  match env.toKernelEnv.addDeclCore 400000000 10000 d none with | .ok _ => return true | .error _ => return false

/-- every definition in the places of an expression that say something: not the types and ways to compute that Lean filled in. -/
partial def saying (env : Environment) (e : Expr) : NameSet := (go e {})
where go (e : Expr) (out : NameSet) : NameSet := match e with
  | .const n _ => out.insert n
  | .app .. => Id.run do
    let mut out := go e.getAppFn out
    let mut t : Option Expr := (e.getAppFn.constName?.bind env.find?).map (·.type)
    for a in e.getAppArgs do
      match t with
      | some (.forallE _ _ b i) => t := some b; if !i.isExplicit then continue
      | _ => t := none
      out := go a out
    return out
  | .lam _ _ b _ => go b out
  | .forallE _ t b _ => go b (go t out)
  | .letE _ _ v b _ => go b (go v out)
  | .mdata _ e | .proj _ _ e => go e out
  | _ => out

/-- what the words leave out, compared with the Lean they are made from. -/
def leftOut (e : Expr) (shown : Std.HashMap String Nat) : MetaM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  for n in saying env e do
    if shown.contains n.toString then continue
    let some ci := env.find? n | continue
    if ← isInstance n then if isLeans env n then continue
    -- how Lean writes types, lists, rows, numbers and choices: the words show what is in them
    if isLeans env n && (ci matches .ctorInfo _ | .inductInfo _ | .recInfo _ || [``OfNat.ofNat, ``Neg.neg, ``Nat.cast, ``Int.ofNat, ``ite, ``dite, ``cond, ``Decidable.decide, ``not, ``and, ``or, ``Prod.fst, ``Prod.snd, ``IntCast.intCast, ``OfScientific.ofScientific, ``Unit.unit, ``PUnit.unit].contains n || signs.any (·.1 == n) || (← isInst ci)) then continue
    if ← isInst ci then if (← forallTelescope ci.type fun _ t => return t.isAppOf ``Decidable) then continue
    if ← isProof (mkConst n (ci.levelParams.map mkLevelParam)) then continue
    out := out.push n.toString
  let mut have' := shown
  for l in literals env e do if !(have'.contains l) then out := out.push l
  return out
where isInst (ci : ConstantInfo) : MetaM Bool := forallTelescope ci.type fun _ t => do
  let some c := t.getAppFn.constName? | return false
  return isClass (← getEnv) c

def typeOf (n : Name) (t : Expr) (k : Expr → R Json) : R Json := bind n t fun x _ => k x

/-- one of the equations of a definition that calls itself. -/
partial def equation (t : Expr) : R Block := do
  match t with
  | .forallE m d b _ => bind m d fun x _ => equation (b.instantiate1 x)
  | _ =>
    let some (_, a, b) := t.eq? | return .mk (← gap t).1 #[]
    let l ← plain a
    let bs ← body b
    if let #[.mk x #[]] := bs then return .mk (l ++ r " is " ++ x) #[]
    return .mk (l ++ r ":") bs

/-- what a definition takes, and what it gives. -/
partial def given (e : Expr) (takes : Array Json) : R (Array Json × Array Block) := do
  match e with
  | .lam m t b bi =>
    if bi.isInstImplicit then return ← bind m t fun x _ => given (b.instantiate1 x) takes
    let ty ← type t
    bind m t fun x s => given (b.instantiate1 x) (takes.push (Json.mkObj [("name", s), ("type", Json.arr (ty.map Piece.json)), ("is", bi.isExplicit)]))
  | _ =>
    -- a rule written without its input, such as `f := g a`
    if let .forallE m t _ _ ← whnfR (← inferType e) then if !e.isForall && !(← inferType e).isSort then
      let ty ← type t
      return ← bind m t fun x s => do given (← whnfCore (mkApp e x)) (takes.push (Json.mkObj [("name", s), ("type", Json.arr (ty.map Piece.json)), ("is", true)]))
    return (takes, ← body e)

/-- the page of one name. -/
partial def page (n : Name) (asked : Bool) : MetaM (Json × Array Name) := do
  let env ← getEnv
  let some ci := env.find? n | throwError "nothing is called {n}"
  let doc := ((← findDocString? env n).getD "").trimAscii.toString
  let lines := match ← findDeclarationRanges? n with | some d => [d.range.pos.line, d.range.endPos.line] | none => []
  let base := [("module", toJson ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString)), ("lines", toJson lines), ("name", toJson n.toString), ("title", toJson (spaced (n.getString!))), ("asked", toJson asked), ("says", toJson doc)]
  let run (k : R (List (String × Json) × Expr)) : MetaM (Json × Array Name) := do
    let ((fields, e), s) ← (k.run {}).run {}
    let left ← leftOut e s.shown
    return (Json.mkObj (base ++ fields ++ [("notes", toJson s.notes), ("gaps", toJson s.gaps), ("steps", toJson s.steps), ("left", toJson left), ("links", toJson (s.links.map toString))]), s.links)
  let tell (b : Array Block) := ("words", Json.arr (b.map Block.json))
  if ci.type.isAppOf `Organum.Record then
    return ← run do return ([("kind", "record"), ("takes", Json.arr #[]), tell #[.mk (r "recorded data: " ++ (← type ci.type.appArg!)) #[]]], ci.type.appArg!)
  match ci with
  | .inductInfo i =>
    if isStructure env n then
      let fs := getStructureFields env n
      return ← run do
        let some (.ctorInfo c) := env.find? i.ctors.head! | throwError "no constructor"
        show' n.toString
        let rec parts (t : Expr) (k : Nat) (out : Array Block) (es : Expr) : R (Array Block × Expr) := do
          match t with
          | .forallE m d b _ =>
            let line ← (if ← isProp d then statement d else type d)
            bind m d fun x _ => do
              if k ≥ i.numParams then
                let f := fs[k - i.numParams]!
                let said := ((← findDocString? env (n ++ f)).getD "").trimAscii.toString
                let under : Array Block := if said == "" then #[] else #[.mk #[.rule "said of it: ", .value said] #[]]
                parts (b.instantiate1 x) (k + 1) (out.push (.mk (#[.name (spaced f.toString) n] ++ r ": " ++ line) under)) es
              else parts (b.instantiate1 x) (k + 1) out es
          | _ => return (out, es)
        let (bs, _) ← parts c.type 0 #[] c.type
        return ([("kind", "structure"), ("takes", Json.arr #[]), tell #[.mk (r "something with these parts:") bs]], c.type)
    return ← run do
      show' n.toString
      let bs ← i.ctors.toArray.mapM fun c => do
        let some (.ctorInfo ci) := env.find? c | throwError "no constructor"
        show' c.toString
        let said := ((← findDocString? env c).getD "").trimAscii.toString
        let rec takesOf (t : Expr) (k : Nat) (ls : Array Line) : R (Array Line) := do
          match t with
          | .forallE m d b _ => let prop ← isProp d; let l ← (if prop then statement d else type d); bind m d fun x s => takesOf (b.instantiate1 x) (k + 1) (if k ≥ i.numParams then ls.push (if prop then l else #[.var s] ++ r ", " ++ l) else ls)
          | _ => return ls
        let ls ← takesOf ci.type 0 #[]
        return Block.mk (#[.name (spaced c.getString!) n] ++ (if ls.isEmpty then #[] else r " with " ++ sep "; " ls)) (if said == "" then #[] else #[.mk #[.rule "said of it: ", .value said] #[]])
      return ([("kind", "kinds"), ("takes", Json.arr #[]), tell #[.mk (r "exactly one of these:") bs]], ci.type)
  | .defnInfo _ | .thmInfo _ =>
    let isThm := ci matches .thmInfo _
    let v := if isThm then ci.type else ci.value!
    -- what calls itself is told by its equations
    let again := !isThm && v.getUsedConstants.any fun c => c.getString! == "brecOn" || c == ``WellFounded.fix || c.getString! == "rec" && !isLeans env c || c == ``List.rec || c == ``Nat.rec
    if again then
      if let some eqs ← (try getEqnsFor? n catch _ => pure none) then
        return ← run do
          let mut out := #[]
          for q in eqs do
            let some qi := (← getEnv).find? q | continue
            out := out.push (← equation qi.type)
          return ([("kind", "definition"), ("again", true), ("takes", Json.arr #[]), tell #[.mk (r "worked out step by step, by these rules:") out]], mkConst ``True)
    run do
      let (v', parts, through, same) ← opening v isThm asked
      for t in through do link t
      let (takes, bs, ps) ← withReader (fun c => { c with parts }) do
        let (takes, bs) ← given v' #[]
        let ps ← parts.mapM fun q => do
          let (takes, bs) ← given q.value #[]
          let said := ((← findDocString? env q.field).getD "").trimAscii.toString
          return Json.mkObj [("name", toJson (spaced q.field.getString!)), ("says", toJson said), ("takes", Json.arr takes), tell bs]
        return (takes, bs, ps)
      let isP ← forallTelescope ci.type fun _ t => return t.isProp
      return ([("kind", toJson (if isThm then "theorem" else if isP then "statement" else "definition")), ("same", toJson same), ("opened", toJson (v' != v)), ("takes", Json.arr takes), tell bs, ("parts", Json.arr ps), ("through", toJson (through.map toString))], mkAppN v' (parts.map (·.value)))
  | _ => run do return ([("kind", "other"), ("takes", Json.arr #[]), tell #[.mk (← gap ci.type).1 #[]]], ci.type)
where
  /-- the opened form and whether the kernel agrees that it is the same. -/
  opening (v : Expr) (isThm asked : Bool) : MetaM (Expr × Array Part × Array Name × Bool) := do
    if !asked && !isThm then return (v, #[], #[], true)
    let parts ← IO.mkRef #[]
    let through ← IO.mkRef #[]
    let v1 ← openUp v parts through
    let (v2, p) ← lambdaTelescope v1 fun xs b => do
      if !(← isProp b) then return (v1, ← mkEqRefl v1)
      let (b, p) ← takeApart b
      let b ← settle b
      let mut p := p
      let mut l := b
      let mut was := v1.beta xs
      for x in xs.reverse do
        let t ← inferType l
        l ← mkLambdaFVars #[x] l
        was ← mkLambdaFVars #[x] was
        p ← mkAppOptM ``funext #[← inferType x, ← mkLambdaFVars #[x] t, was, l, ← mkLambdaFVars #[x] p]
      return (l, p)
    -- v = v1 by unfolding alone, v1 = v2 by the proof; the kernel checks both in one go
    let fill (e : Expr) : MetaM Expr := do
      let mut e := e
      for q in (← parts.get).reverse do e := e.replace fun x => if x.isMVar && x.mvarId! == q.hole then some q.value else none
      return e
    return (v2, ← parts.get, ← through.get, ← kernelSays v (← fill v2) (← fill p))

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (mods, names) := args.span (· != "--")
  let env ← importModules ((mods.map ({module := ·.toName})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000}
  let act : MetaM Unit := do
    let mut todo := (names.drop 1).map fun n => (n.toName, true)
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let (n, asked) := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      try
        let (j, more) ← page n asked
        IO.println j.compress
        todo := todo ++ (more.toList.filter fun m => !isLeans env m).map (·, false)
      catch x =>
        IO.println (Json.mkObj [("name", toJson n.toString), ("asked", toJson asked), ("failed", toJson (← x.toMessageData.toString))]).compress
  discard <| (act.run' {} {}).toIO ctx {env}
