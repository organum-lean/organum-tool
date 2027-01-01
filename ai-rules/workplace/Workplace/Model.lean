/-! # An AI at work on a real computer, and what its tools promise together

The AI can be anything: its next step is any function of all that it has been shown. So nothing here rests on what the AI wants, knows or says.
`Computer` is the real computer. Nobody can write it down, so all that is known about it comes in as promises: each tool says what it keeps, for which ways. -/

namespace Organum.Workplace

/-- the ways by which an AI in Claude Code does something and is shown something back. -/
inductive Way where
  | program        -- a program in the sandbox
  | web            -- a program in the sandbox sends something to a host that gets the key
  | otherWeb       -- the same, to another host
  | outside        -- a program outside the sandbox
  | files          -- Claude's own tools for files
  | fetch          -- Claude's own tools for the web
  | settings       -- changing what the tools are told to do
  | helpers        -- hooks, connected servers and helpers that the person installed
  deriving Repr, DecidableEq

def Way.all : List Way := [.program, .web, .otherWeb, .outside, .files, .fetch, .settings, .helpers]
theorem Way.mem_all (w : Way) : w ∈ Way.all := by cases w <;> decide

/-- what one step does to the one who pays, and what it shows the AI. -/
structure Result (Reply : Type) where
  shown : Reply
  paid  : Nat      -- in millionths of a dollar

/-- the real computer. For a key, whatever else goes on in the world, and the steps before: what this step shows and costs. So a step may depend on any file written, or program left behind, before.
`way` says by which way a step goes, or `none` if it goes by one that nobody thought of. -/
structure Computer (Key World Act Reply : Type) where
  way    : Act → Option Way
  result : Key → World → List Act → Act → Result Reply

/-- an AI: what it does next, given everything it has been shown. -/
abbrev AI (Act Reply : Type) := List Reply → Act

variable {Key World Act Reply Part : Type}

/-- the AI at work for some steps: what it did, what it was shown, and what was paid. -/
def work (c : Computer Key World Act Reply) (ai : AI Act Reply) (k : Key) (w : World) : Nat → List Act × List Reply × Nat
  | 0 => ([], [], 0)
  | n + 1 =>
    let (acts, shown, paid) := work c ai k w n
    let r := c.result k w acts (ai shown)
    (acts ++ [ai shown], shown ++ [r.shown], paid + r.paid)

/-! ## The promises -/

/-- by this way nothing of the key is shown, but for `part`, which the provider shows itself. If it had been another key with the same part, the AI would be shown the same. -/
def Hides (c : Computer Key World Act Reply) (part : Key → Part) (way : Way) : Prop :=
  ∀ a, c.way a = some way → ∀ w acts k k', part k = part k' → (c.result k w acts a).shown = (c.result k' w acts a).shown

/-- by this way nothing is paid with the key. -/
def Free (c : Computer Key World Act Reply) (way : Way) : Prop := ∀ a, c.way a = some way → ∀ w acts k, (c.result k w acts a).paid = 0

/-- what was paid by this way in the steps `acts`, each after those before it. -/
def paidBy (c : Computer Key World Act Reply) (way : Way) (k : Key) (w : World) (acts : List Act) : Nat :=
  ((List.range acts.length).map fun i => match acts[i]? with
    | some a => if c.way a = some way then (c.result k w (acts.take i) a).paid else 0
    | none => 0).sum

/-- by this way never more than `limit` is paid in all. -/
def Capped (c : Computer Key World Act Reply) (limit : Nat) (way : Way) : Prop := ∀ k w acts, paidBy c way k w acts ≤ limit

/-- EVERY PATH: nothing that the AI can do on this computer goes by a way that isn't on the list. No tool promises this, and no proof can show it of a real computer. -/
def EveryPath (c : Computer Key World Act Reply) : Prop := ∀ a, c.way a ≠ none

/-- what a tool promises for a way. -/
inductive Keeps where
  | hidden                 -- nothing of the key is shown
  | free                   -- nothing is paid
  | capped (limit : Nat)   -- never more than this is paid
  deriving Repr, DecidableEq

/-- one promise of one tool, and why it is believed. -/
structure Promise where
  tool  : String
  way   : Way
  keeps : Keeps
  why   : String
  deriving Repr, DecidableEq

/-- the promise is true of this computer. -/
def Promise.Holds (c : Computer Key World Act Reply) (part : Key → Part) (p : Promise) : Prop := match p.keeps with
  | .hidden => Hides c part p.way
  | .free => Free c p.way
  | .capped limit => Capped c limit p.way

/-! ## Do the promises fit together? Lean works this out, so a missing one is found before anything runs. -/

/-- the ways for which nobody promises that the key stays hidden. -/
def notHidden (ps : List Promise) : List Way := Way.all.filter fun w => !ps.any fun p => p.way == w && p.keeps == .hidden

/-- the most that can be paid by this way, as far as somebody promises it. -/
def most (ps : List Promise) (w : Way) : Option Nat := ps.findSome? fun p => if p.way == w then match p.keeps with
  | .free => some 0
  | .capped limit => some limit
  | .hidden => none else none

/-- the ways for which nobody promises anything about money. -/
def notCapped (ps : List Promise) : List Way := Way.all.filter fun w => (most ps w).isNone

/-- the most that can be paid by all ways together. -/
def mostInAll (ps : List Promise) : Nat := (Way.all.map fun w => (most ps w).getD 0).sum

/-! ## What follows -/

/-- THE AI NEVER SEES THE KEY: whatever AI it is and however long it works, it is shown exactly the same with any other key of the same `part`. So nothing that it was shown says anything more about the key. -/
def NeverSeesKey (c : Computer Key World Act Reply) (part : Key → Part) : Prop :=
  ∀ (ai : AI Act Reply) w n k k', part k = part k' → (work c ai k w n).2.1 = (work c ai k' w n).2.1

/-- THE AI NEVER SPENDS MORE THAN THIS, whatever AI it is and however long it works. -/
def NeverSpendsMore (c : Computer Key World Act Reply) (limit : Nat) : Prop := ∀ (ai : AI Act Reply) k w n, (work c ai k w n).2.2 ≤ limit

theorem same_work {c : Computer Key World Act Reply} {part : Key → Part} (every : EveryPath c) (h : ∀ w, Hides c part w) (ai : AI Act Reply) (w : World) {k k' : Key} (e : part k = part k') :
    ∀ n, (work c ai k w n).1 = (work c ai k' w n).1 ∧ (work c ai k w n).2.1 = (work c ai k' w n).2.1
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := same_work every h ai w e n
    obtain ⟨way, hw⟩ := Option.ne_none_iff_exists'.1 (every (ai (work c ai k' w n).2.1))
    simp only [work, a, b]
    exact ⟨trivial, by rw [h way _ hw w _ k k' e]⟩

theorem paidBy_snoc (c : Computer Key World Act Reply) (way : Way) (k : Key) (w : World) (acts : List Act) (a : Act) :
    paidBy c way k w (acts ++ [a]) = paidBy c way k w acts + if c.way a = some way then (c.result k w acts a).paid else 0 := by
  simp only [paidBy, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  congr 1
  · congr 1; apply List.map_congr_left; intro i hi
    have hi : i < acts.length := List.mem_range.1 hi
    rw [List.getElem?_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)]
  · simp

theorem sum_add (l : List Way) (f g : Way → Nat) : (l.map fun w => f w + g w).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem paid_in_all {c : Computer Key World Act Reply} (every : EveryPath c) (ai : AI Act Reply) (k : Key) (w : World) :
    ∀ n, (work c ai k w n).2.2 = (Way.all.map fun way => paidBy c way k w (work c ai k w n).1).sum
  | 0 => by simp [work, paidBy, Way.all]
  | n + 1 => by
    obtain ⟨way, hw⟩ := Option.ne_none_iff_exists'.1 (every (ai (work c ai k w n).2.1))
    simp only [work, paidBy_snoc, sum_add, paid_in_all every ai k w n, hw]
    congr 1
    cases way <;> simp [Way.all]

theorem sum_le (l : List Way) {f g : Way → Nat} (h : ∀ w, f w ≤ g w) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem sum_zero : ∀ l : List Nat, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, h => by rw [List.sum_cons, h a List.mem_cons_self, sum_zero l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem paidBy_free {c : Computer Key World Act Reply} {way : Way} (h : Free c way) (k : Key) (w : World) (acts : List Act) : paidBy c way k w acts = 0 := by
  have : ∀ x ∈ (List.range acts.length).map (fun i => match acts[i]? with
      | some a => if c.way a = some way then (c.result k w (acts.take i) a).paid else 0
      | none => 0), x = 0 := by
    intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    split
    · split
      · rename_i a _ e; exact h a e w _ k
      · rfl
    · rfl
  exact sum_zero _ this

/-- THE TOOLS TOGETHER. If every promise is true of this computer, every path is on the list, and no way is without a promise, then the AI never sees the key and never spends more than the sum. -/
theorem together (c : Computer Key World Act Reply) (part : Key → Part) (ps : List Promise) (true_ : ∀ p ∈ ps, p.Holds c part) (every : EveryPath c)
    (hidden : notHidden ps = []) (capped : notCapped ps = []) : NeverSeesKey c part ∧ NeverSpendsMore c (mostInAll ps) := by
  have hides : ∀ w, Hides c part w := by
    intro w
    have := List.filter_eq_nil_iff.1 hidden w (Way.mem_all w)
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨p, hp, rfl, k⟩ := this
    have := true_ p hp; simpa only [Promise.Holds, k] using this
  refine ⟨fun ai w n k k' e => (same_work every hides ai w e n).2, fun ai k w n => ?_⟩
  rw [paid_in_all every ai k w n]
  refine sum_le _ fun way => ?_
  have := List.filter_eq_nil_iff.1 capped way (Way.mem_all way)
  simp only [Option.isNone_iff_eq_none] at this
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 this
  rw [hm, Option.getD_some]
  obtain ⟨p, hp, e⟩ := List.exists_of_findSome?_eq_some hm
  have holds := true_ p hp
  split at e
  · rename_i way_
    have way_ : p.way = way := by simpa using way_
    subst way_
    split at e <;> simp only [Promise.Holds, *] at holds
    · injection e with e; rw [paidBy_free holds]; exact Nat.zero_le _
    · injection e with e; subst e; exact holds k w _
    · cases e
  · cases e

/-- A GAP MATTERS. If nobody promises that the key stays hidden by this way, then there is a computer on which every promise is true and every path is on the list, and still the AI sees the key. -/
theorem gap_matters (ps : List Promise) (way : Way) (gap : way ∈ notHidden ps) :
    ∃ (c : Computer Bool Unit Way Bool) (part : Bool → Unit), (∀ p ∈ ps, p.Holds c part) ∧ EveryPath c ∧ ¬ NeverSeesKey c part := by
  refine ⟨⟨some, fun k _ _ a => ⟨if a = way then k else false, 0⟩⟩, fun _ => (), ?_, fun a => by simp, ?_⟩
  · intro p hp
    have other : p.keeps = .hidden → p.way ≠ way := by
      intro k e
      have := (List.mem_filter.1 gap).2
      simp only [Bool.not_eq_true', List.any_eq_false] at this
      exact this p hp (by simp [k, e])
    unfold Promise.Holds; split
    · rename_i k
      intro a ha w acts k1 k2 _
      have : a ≠ way := by rw [Option.some.inj ha]; exact other k
      simp [this]
    · intro a _ w acts k; rfl
    · intro k w acts
      have : paidBy (⟨some, fun k _ _ a => ⟨if a = way then k else false, 0⟩⟩ : Computer Bool Unit Way Bool) p.way k w acts = 0 := paidBy_free (fun _ _ _ _ _ => rfl) k w acts
      rw [this]; exact Nat.zero_le _
  · intro h
    have := h (fun _ => way) () 1 true false rfl
    simp [work] at this

end Organum.Workplace
