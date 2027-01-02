import Workplace.Model
import Workplace.Data.Promises

/-! What was asked of an AI that works with a key, and the promises it rests on. -/

namespace Organum.Workplace

/-- the way with this name. -/
def wayNamed (name : String) : Option Way := [("program", .program), ("web", .web), ("otherWeb", .otherWeb), ("outside", .outside), ("files", .files), ("fetch", .fetch), ("settings", .settings), ("helpers", .helpers)].lookup name

/-- what is kept, from its name and its limit. A cap without a limit is no promise. -/
def keepsNamed (name : String) (limit : Option Nat) : Option Keeps := match name, limit with
  | "hidden", _ => some .hidden
  | "free", _ => some .free
  | "capped", some n => some (.capped n)
  | _, _ => none

/-- the promises in the record. A row whose words aren't known counts for nothing, so its way shows up as a gap. -/
def given : List Promise := promises.value.filterMap fun r => do return ⟨r.tool, ← wayNamed r.way, ← keepsNamed r.keeps r.limit, r.why⟩

/-- Whatever AI is at work, and however long: if every promise in the record is true of the computer, and nothing can be done there by a way that isn't on the list, then the AI never sees the key, apart from the part that the provider shows itself, and never spends more than 2 dollars with it. -/
def KeyIsSafe : Prop :=
  ∀ (Key World Act Reply Part : Type) (computer : Computer Key World Act Reply) (shown : Key → Part),
    (∀ p ∈ given, p.Holds computer shown) → EveryPath computer → NeverSeesKey computer shown ∧ NeverSpendsMore computer 2000000

/-- the promises can all be true at once, on a computer that has every way, where the AI can really spend money, and where the key does its work. So `KeyIsSafe` isn't empty. -/
theorem promises_can_hold : ∃ computer : Computer Bool Unit Way Bool, (∀ p ∈ given, p.Holds computer fun _ => ()) ∧ EveryPath computer ∧
    ∃ ai : AI Way Bool, (work computer ai true () 1).2.2 = 2000000 := by
  let c : Computer Bool Unit Way Bool := ⟨some, fun _ _ acts a => ⟨true, if a = .web ∧ Way.web ∉ acts then 2000000 else 0⟩⟩
  have hides : ∀ w, Hides c (fun _ => ()) w := fun _ _ _ _ _ _ _ _ => rfl
  have free : ∀ w, w ≠ .web → Free c w := by
    intro w hw a ha _ _ _
    have : a ≠ .web := by rw [Option.some.inj ha]; exact hw
    simp [c, this]
  have capped : Capped c 2000000 .web := by
    intro k w acts
    have : ∀ rev : List Way, paidBy c .web k w rev.reverse ≤ if Way.web ∈ rev then 2000000 else 0 := by
      intro rev
      induction rev with
      | nil => simp [paidBy]
      | cons a rev ih =>
        rw [List.reverse_cons, paidBy_snoc]
        by_cases e : a = .web
        · subst e; by_cases m : Way.web ∈ rev <;> simp_all [c]
        · have e' : Way.web ≠ a := fun h => e h.symm
          simpa [c, e, e'] using ih
    have := this acts.reverse
    rw [List.reverse_reverse] at this
    exact Nat.le_trans this (by split <;> decide)
  have fits : ∀ p ∈ given, p.keeps = .hidden ∨ (p.keeps = .free ∧ p.way ≠ .web) ∨ (p.keeps = .capped 2000000 ∧ p.way = .web) := by decide +kernel
  refine ⟨c, fun p hp => ?_, fun a => by simp [c], fun _ => .web, by simp [work, c]⟩
  rcases fits p hp with h | ⟨h, w⟩ | ⟨h, w⟩ <;> simp only [Promise.Holds, h]
  · exact hides _
  · exact free _ w
  · rw [w]; exact capped

end Organum.Workplace
