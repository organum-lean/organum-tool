import Organum.Core

/-! What it means to have done the prompt "formalize this whole text". A person certifies a challenge made with `Formalizes`. It doesn't say that the text is
right: that is asked by the questions that hang from it, each a challenge of its own. -/

namespace Organum.PROJECT

/-- one sentence of a source, as printed. The software cuts the text into sentences, so nobody chooses which ones count. -/
structure Sentence where
  source : String
  n      : Nat
  words  : String
  deriving Repr, DecidableEq, Inhabited

/-- the sentence with this number, so that a tree needn't repeat the words. -/
def nth (text : List Sentence) (n : Nat) : Sentence := text.getD (n - 1) default

/-- a sentence by its source and number. -/
abbrev Ref := String × Nat

/-- a question about a table, with made-up tables that show what it accepts, what it refuses, and that it can tell a true claim from a false one. -/
structure Question where
  Table : Type
  Reply : Type
  /-- when a reply is right for a table. -/
  asks : Table → Reply → Prop
  /-- made-up tables, each with a reply that the person would call right. -/
  right : List (Table × Reply)
  /-- made-up tables, each with a reply that looks fine and that the person would call wrong. -/
  wrong : List (Table × Reply)
  /-- a made-up table, as large as the real one, in which the sentence is true, with the reply. -/
  ifTrue : Table × Reply
  /-- the same for a table in which the sentence is false. -/
  ifFalse : Table × Reply
  /-- the real table: the value of a record. -/
  real : Table

/-- it accepts at least two made-up right replies and refuses at least two wrong ones, and what is right if the sentence is true is wrong if it is false. -/
def Question.tried (q : Question) : Prop :=
  2 ≤ q.right.length ∧ 2 ≤ q.wrong.length ∧ (∀ x ∈ q.right, q.asks x.1 x.2) ∧ (∀ x ∈ q.wrong, ¬ q.asks x.1 x.2) ∧
  q.asks q.ifTrue.1 q.ifTrue.2 ∧ q.asks q.ifFalse.1 q.ifFalse.2 ∧ ¬ q.asks q.ifFalse.1 q.ifTrue.2 ∧ ¬ q.asks q.ifTrue.1 q.ifFalse.2

/-- the question was tried on made-up tables, and the reply is right for the real one. Each question's own challenge says this. -/
def Question.Answered (q : Question) (reply : q.Reply) : Prop := q.tried ∧ q.asks q.real reply

/-- a conclusion drawn from what was found, with what has to be assumed for it. `World` is everything that nobody can read off the data. -/
structure Argument where
  World : Type
  /-- what the answers it uses say about the world. -/
  found : World → Prop
  /-- what is assumed besides. -/
  assumed : World → Prop
  /-- the sentence itself. -/
  so : World → Prop
  /-- what follows if the assumption is false: `fun _ => True` if nothing does. -/
  otherwise : World → Prop
  /-- whether the conclusion needs the assumption. -/
  needed : Bool

/-- the conclusion follows, and it is said what follows if the assumption is false. What was found fits a world where the assumption holds. If it is needed, what was
found also fits a world in which the conclusion is false; if it isn't, the conclusion follows without it. -/
def Argument.Holds (a : Argument) : Prop :=
  (∀ w, a.found w → a.assumed w → a.so w) ∧ (∀ w, a.found w → ¬ a.assumed w → a.otherwise w) ∧ (∃ w, a.found w ∧ a.assumed w) ∧
  match a.needed with
  | true => ∃ w, a.found w ∧ ¬ a.so w
  | false => ∀ w, a.found w → a.so w

/-- how a sentence ended. -/
inductive Ending where
  /-- it was put as a question about data, and answered. -/
  | tested (q : Question) (reply : q.Reply)
  /-- it is a conclusion from other sentences, which stand in `needs`, with the assumptions in `assumes`. Lean checked the step. -/
  | derived (argument : Argument)
  /-- it rests on sentences of the papers it cites. They have places of their own, one step deeper, and stand in `needs`. -/
  | follows
  /-- it is only what a source says: nobody looked behind it. -/
  | printed (why : String)
  /-- it claims something, and that couldn't be tested. -/
  | cannot (why : String)
  /-- it claims nothing about the world: a heading, a definition, thanks. -/
  | noClaim (why : String)

/-- a sentence's place in the tree. -/
structure Place where
  sentence : Sentence
  /-- 0 in the text itself, 1 in a paper it cites, and so on. -/
  depth : Nat
  ending : Ending
  /-- what came out, in plain words. Lean doesn't compare them with the reply. -/
  says : String := ""
  /-- the assumptions it rests on, by name. -/
  assumes : List String := []
  /-- the other sentences it rests on. Each has a lower `rank`, so nothing rests on itself. -/
  needs : List Ref := []
  rank : Nat := 0

def Place.ref (x : Place) : Ref := (x.sentence.source, x.sentence.n)

/-- something that is taken as true and wasn't tested here. -/
structure Assumption where
  name : String
  words : String
  deriving Repr, DecidableEq

/-- something that might turn out false: an assumption, or a sentence, for example because its data were wrong. -/
inductive Doubt where
  | assumption (name : String)
  | sentence (ref : Ref)
  deriving Repr, DecidableEq

/-- the doubt is about this place itself. -/
def Doubt.hits (d : Doubt) (x : Place) : Bool := match d with
  | .assumption a => x.assumes.contains a
  | .sentence r => x.ref == r

/-- `lost` are exactly the sentences that lose their support if the doubt is right: those it is about, and those that need one that is lost. -/
def isLoss (tree : List Place) (d : Doubt) (lost : List Ref) : Bool := tree.all fun x => lost.contains x.ref == (d.hits x || x.needs.any lost.contains)

/-- the form of one place: a reason where there is no answer, nothing deeper than allowed, and all that it rests on is there. -/
def Place.inOrder (deepest : Nat) (known : List String) (tree : List Place) (x : Place) : Bool :=
  x.depth ≤ deepest && x.assumes.all known.contains && x.needs.all (fun r => tree.any fun y => y.ref == r && y.rank < x.rank) &&
  match x.ending with
  | .tested .. => x.says != ""
  | .derived a => x.says != "" && !x.needs.isEmpty && a.needed == !x.assumes.isEmpty
  | .follows => x.needs.any fun r => tree.any fun y => y.ref == r && y.depth == x.depth + 1
  | .printed why | .cannot why | .noClaim why => why != ""

/-- the form of the whole tree. Every sentence of the text has one place, in order. No sentence has two. Every place is in order. The assumptions in `named` are
among those listed, and for each listed one it is said what is lost without it. -/
def inOrder (text : List Sentence) (deepest : Nat) (named : List String) (tree : List Place) (assumptions : List Assumption) (whatIf : List (Doubt × List Ref)) : Bool :=
  (tree.filter (·.depth == 0)).map (·.sentence) == text && (tree.map (·.ref)).eraseDups.length == tree.length && tree.all (·.inOrder deepest (assumptions.map (·.name)) tree) &&
  named.all (assumptions.map (·.name)).contains && assumptions.all (fun a => a.words != "" && whatIf.any (·.1 == .assumption a.name)) && whatIf.all fun w => isLoss tree w.1 w.2

/-- every answer in the tree is right for its real table, and every conclusion follows. -/
def allAnswered : List Place → Prop
  | [] => True
  | x :: rest => (match x.ending with | .tested q reply => q.Answered reply | .derived a => a.Holds | _ => True) ∧ allAnswered rest

/-- THE TASK. Every sentence of the text has its place, papers it rests on are followed at most `deepest` steps, every question put to data is answered, every conclusion follows, and for each
assumption it is said which sentences lose their support without it. `named` are assumptions that must be among them. -/
def Formalizes (text : List Sentence) (deepest : Nat) (named : List String) (tree : List Place) (assumptions : List Assumption) (whatIf : List (Doubt × List Ref)) : Prop :=
  inOrder text deepest named tree assumptions whatIf = true ∧ allAnswered tree

/-! What follows from it. -/

theorem empty_question_refused (q : Question) (all : ∀ t r, q.asks t r) : ¬ q.tried := fun h => h.2.2.2.2.2.2.1 (all _ _)

theorem answers_hold {tree : List Place} (h : allAnswered tree) (x : Place) (hx : x ∈ tree) (q r) (e : x.ending = .tested q r) : q.asks q.real r := by
  induction tree with
  | nil => cases hx
  | cons y rest ih =>
    cases hx with
    | head => have := h.1; rw [e] at this; exact this.2
    | tail _ hx => exact ih h.2 hx

theorem nothing_left_out {text deepest named tree assumptions whatIf} (h : Formalizes text deepest named tree assumptions whatIf) (s : Sentence) (hs : s ∈ text) :
    ∃ x ∈ tree, x.sentence = s ∧ x.depth = 0 := by
  have := h.1; simp only [inOrder, Bool.and_eq_true, beq_iff_eq] at this
  rw [← this.1.1.1.1.1] at hs; simp at hs; obtain ⟨x, ⟨hx, d⟩, e⟩ := hs; exact ⟨x, hx, e, d⟩

/-- WHAT STILL STANDS. Say what is true with `T`, and which assumptions hold with `W`. If each place's own step is good (its sentence is true whenever its assumptions
hold and all it needs is true), and everything holds but the assumption in doubt, then every sentence that isn't listed as lost is still true. About the lost ones it says nothing. -/
theorem still_stands {deepest known tree} (order : tree.all (·.inOrder deepest known tree) = true) (a : String) (lost : List Ref) (hl : isLoss tree (.assumption a) lost = true)
    (W : String → Prop) (T : Ref → Prop) (step : ∀ x ∈ tree, (∀ b ∈ x.assumes, W b) → (∀ r ∈ x.needs, T r) → T x.ref) (others : ∀ b, b ≠ a → W b) :
    ∀ x ∈ tree, x.ref ∉ lost → T x.ref := by
  have key : ∀ n, ∀ x ∈ tree, x.rank < n → x.ref ∉ lost → T x.ref := by
    intro n
    induction n with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hr hn
      have hl' := List.all_eq_true.mp hl x hx
      have no : lost.contains x.ref = false := by simpa using hn
      rw [no] at hl'
      have hl' : Doubt.hits (.assumption a) x = false ∧ x.needs.any lost.contains = false := by simpa using hl'
      refine step x hx (fun b hb => others b fun e => ?_) fun r hr' => ?_
      · subst e; have := hl'.1; simp [Doubt.hits, hb] at this
      · have o := List.all_eq_true.mp order x hx
        simp only [Place.inOrder, Bool.and_eq_true] at o
        have := List.all_eq_true.mp o.1.2 r hr'
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        obtain ⟨y, hy, e, lt⟩ := this
        have : lost.contains r = false := by have := List.any_eq_false.mp hl'.2 r hr'; simpa using this
        exact e ▸ ih y hy (by omega) (by rw [e]; simpa using this)
  exact fun x hx => key (x.rank + 1) x hx (Nat.lt_succ_self _)

/-! For the page that the software makes: the tree as text. -/

def pageLine (l : List String) : String := "[" ++ ", ".intercalate (l.map String.quote) ++ "]"
def refText (r : Ref) : String := s!"{r.1} {r.2}"

def Place.text (x : Place) : String :=
  let (kind, why) := match x.ending with | .tested .. => ("tested", "") | .derived _ => ("derived", "") | .follows => ("follows", "") | .printed w => ("printed", w) | .cannot w => ("cannot", w) | .noClaim w => ("noClaim", w)
  "[\"place\", " ++ ", ".intercalate [pageLine [x.sentence.source, toString x.sentence.n, x.sentence.words, toString x.depth, kind, why, x.says], pageLine x.assumes, pageLine (x.needs.map refText)] ++ "]"

/-- the tree, the assumptions and what is lost without them, taken from an accepted answer. -/
def pageOf {text deepest named tree assumptions whatIf} (_ : Formalizes text deepest named tree assumptions whatIf) : String :=
  "\n".intercalate (tree.map Place.text ++ assumptions.map (fun a => "[\"assumption\", " ++ pageLine [a.name, a.words] ++ "]") ++
    whatIf.map fun w => "[\"without\", " ++ pageLine [match w.1 with | .assumption a => a | .sentence r => refText r] ++ ", " ++ pageLine (w.2.map refText) ++ "]")

/-! Made-up texts: a good tree is accepted and bad ones are refused. -/

private def s1 : Sentence := ⟨"text", 1, "Ponds hold 83 frogs."⟩
private def s2 : Sentence := ⟨"text", 2, "So frogs are common, because they need water [1]."⟩
private def s3 : Sentence := ⟨"text", 3, "We thank Ann."⟩
private def c1 : Sentence := ⟨"ref 1", 7, "Without water, frogs died within a day."⟩
private def sums : Question := { Table := List Nat, Reply := Nat, asks := fun t r => r = t.sum, right := [([1, 2], (3 : Nat)), ([], (0 : Nat))], wrong := [([1, 2], (2 : Nat)), ([4], (0 : Nat))],
                                 ifTrue := ([40, 43], (83 : Nat)), ifFalse := ([4, 3], (7 : Nat)), real := [41, 42] }
/-- what is seen arose and was kept. The conclusion "it was kept more" needs the assumption that nothing arose more. -/
private def cause : Argument := { World := Nat × Nat, found := fun w => 1 < w.1 * w.2, assumed := fun w => w.1 ≤ 1, so := fun w => 1 < w.2, otherwise := fun w => 1 < w.1, needed := true }
example : cause.Holds := by
  refine ⟨?_, ?_, ⟨(1, 2), by simp [cause]⟩, ⟨(2, 1), by simp [cause]⟩⟩
  · intro w f a; simp only [cause] at *; exact Nat.lt_of_lt_of_le f (by have := Nat.mul_le_mul_right w.2 a; omega)
  · intro w _ n; simp only [cause] at *; omega
private def places : List Place := [{ sentence := s1, depth := 0, ending := .tested sums (83 : Nat), says := "83 frogs", assumes := ["counts are right"] },
  { sentence := s2, depth := 0, ending := .follows, needs := [("text", 1), ("ref 1", 7)], rank := 1 }, { sentence := s3, depth := 0, ending := .noClaim "thanks" },
  { sentence := c1, depth := 1, ending := .printed "the paper gives no table" }]
private def taken : List Assumption := [⟨"counts are right", "Nobody counted a frog twice."⟩]
private def without : List (Doubt × List Ref) := [(.assumption "counts are right", [("text", 1), ("text", 2)]), (.sentence ("ref 1", 7), [("ref 1", 7), ("text", 2)])]

example : Formalizes [s1, s2, s3] 1 ["counts are right"] places taken without :=
  ⟨by decide +kernel, ⟨⟨by decide, by decide, by unfold sums; decide, by unfold sums; decide, by simp [sums], by simp [sums], by simp [sums], by simp [sums]⟩, by simp [sums]⟩, trivial, trivial, trivial, trivial⟩
example : inOrder [s1, s2, s3, ⟨"text", 4, "Newts are gone."⟩] 1 [] places taken without = false := by decide +kernel      -- a sentence is left out
example : inOrder [s1, s2, s3] 1 [] (places.take 3) taken without = false := by decide +kernel                             -- a cited sentence has no place
example : inOrder [s1, s2, s3] 0 [] places taken without = false := by decide +kernel                                      -- deeper than allowed
example : inOrder [s1, s2, s3] 1 ["newts exist"] places taken without = false := by decide +kernel                         -- a named assumption is missing
example : inOrder [s1, s2, s3] 1 [] places taken [(.assumption "counts are right", [("text", 1)])] = false := by decide +kernel      -- not all that is lost

end Organum.PROJECT
