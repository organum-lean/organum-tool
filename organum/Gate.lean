/-! Follows `Workflow.lean`, and `Team.lean` where each paper has an AI of its own. After it comes `AloneGate.lean` or `TeamGate.lean`, which adds further rules, if any, and starts it. The gate of a closed project: no step of the work happens unless it says yes. Usage:
`lean --run` on all of them in one file, then one request on each line, with tabs between its parts:
`add` or `ask`, and the step: n, who, did, what, about, before, mark.

`add` puts the step into the log if every rule allows it, and only then the answer is `yes`. `ask` tells whether it would be allowed, and changes nothing.
If a rule forbids the step, the answer is `no` and the rule's name.

Lean checks the proofs below each time the gate is started, before it answers anything. They say: whatever is requested, in whatever order and for however long,
the log that the gate holds keeps the nine rules, and those that were added. They don't say that the software around it asks before each step and does only what was allowed. -/

namespace Organum.PROJECT

/-- what the software writes beside a certified challenge that is about the log itself, such as `HowIWorked`. -/
def isRules (s : Step) : Bool := s.did == "certified" && s.about == "rules"

/-- `rulesComeFirst`, for every challenge about the log at once: a person certifies one before any value is shown, and none is certified afterwards.
A name that was certified as one of these isn't certified as something else, nor the other way round. -/
def someRulesFirst : Rule := fun before s =>
  (s.did != "values" || before.any isRules) &&
  (!isRules s || (s.who == "person" && !before.any (·.did == "values"))) &&
  (s.did != "certified" || before.all fun c => !(c.did == "certified" && c.what == s.what) || c.about == s.about)

/-- the rules that the gate keeps, with their names. -/
def gateRules : List (String × Rule) := [
  ("nothingMissing", nothingMissing), ("valuesAfterCertifying", valuesAfterCertifying), ("rulesComeFirst", someRulesFirst),
  ("onlyIfLeft", onlyIfLeft), ("allFixedFirst", allFixedFirst), ("methodFirst", methodFirst),
  ("testedBeforeReal", testedBeforeReal), ("sameAfterReal", sameAfterReal), ("samplesStayOut", samplesStayOut)]

/-- the first rule that forbids the step, if there is one. `more` are the rules that a project has beyond the nine. -/
def forbids (more : List (String × Rule)) (log : List Step) (s : Step) : Option String := ((gateRules ++ more).find? fun r => !r.2 log s).map (·.1)

inductive Request where
  | ask (s : Step)
  | add (s : Step)

/-- what the gate does with one request: the log afterwards, and the rule that forbids the step. The program below runs this function. -/
def answerTo (more : List (String × Rule)) (log : List Step) : Request → List Step × Option String
  | .ask s => (log, forbids more log s)
  | .add s => match forbids more log s with
    | none => (log ++ [s], none)
    | some r => (log, some r)

/-- the log after any requests, one after the other, by whomever and for whatever reason. -/
def logAfter (more : List (String × Rule)) (requests : List Request) : List Step := requests.foldl (fun log r => (answerTo more log r).1) []

/-! ### What is proved -/

theorem allowed_iff (more : List (String × Rule)) (log : List Step) (s : Step) : forbids more log s = none ↔ ∀ r ∈ gateRules ++ more, r.2 log s = true := by
  simp only [forbids, Option.map_eq_none_iff, List.find?_eq_none]; simp

theorem always_nil (rule : Rule) : Always rule [] := fun i h => absurd h (Nat.not_lt_zero i)

theorem always_snoc {rule : Rule} {log : List Step} {s : Step} (h : Always rule log) (ok : rule log s = true) : Always rule (log ++ [s]) := by
  intro i hi
  by_cases e : i < log.length
  · rw [List.getElem_append_left e, List.take_append_of_le_length (Nat.le_of_lt e)]; exact h i e
  · have e : i = log.length := by simp at hi; omega
    subst e; simpa using ok

/-- The answer is yes exactly when the step is put into the log. -/
theorem yes_iff_added (more : List (String × Rule)) (log : List Step) (s : Step) :
    ((answerTo more log (.add s)).2 = none ↔ (answerTo more log (.add s)).1 = log ++ [s]) ∧ ((answerTo more log (.add s)).2 ≠ none ↔ (answerTo more log (.add s)).1 = log) := by
  simp only [answerTo]; split <;> simp

/-- Whatever is requested, each rule holds at every step in the log. -/
theorem rules_kept (more : List (String × Rule)) (requests : List Request) : ∀ r ∈ gateRules ++ more, Always r.2 (logAfter more requests) := by
  suffices ∀ log, (∀ r ∈ gateRules ++ more, Always r.2 log) → ∀ r ∈ gateRules ++ more, Always r.2 (requests.foldl (fun log r => (answerTo more log r).1) log) from
    this [] fun r _ => always_nil r.2
  induction requests with
  | nil => exact fun _ h => h
  | cons q _ ih =>
    refine fun log h => ih _ ?_
    match q with
    | .ask s => exact h
    | .add s =>
      intro r hr
      simp only [answerTo]
      split
      · rename_i ok; exact always_snoc (h r hr) ((allowed_iff more log s).1 ok r hr)
      · exact h r hr

/-- Once a person certified some rules in time, `rulesComeFirst` holds for them by their name. -/
theorem rulesComeFirst_of {log : List Step} (h : Always someRulesFirst log) {c : Step} (hc : c ∈ log) (isR : isRules c = true) :
    Always (rulesComeFirst c.what) log := by
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hc
  have at_j := h j hj
  simp only [ej, someRulesFirst, isR, Bool.and_eq_true, Bool.not_true, Bool.false_or] at at_j
  have cert : c.did = "certified" ∧ c.about = "rules" := by simpa [isRules] using isR
  have who : c.who = "person" := by simpa using at_j.1.2.1
  have before_j : ∀ k, (hk : k < log.length) → k < j → log[k].did ≠ "values" := by
    intro k hk lt e
    have := at_j.1.2.2
    simp only [Bool.not_eq_true', List.any_eq_false] at this
    exact this log[k] (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩) (by simpa using e)
  intro i hi
  have at_i := h i hi
  simp only [someRulesFirst, Bool.and_eq_true] at at_i
  simp only [rulesComeFirst, Bool.and_eq_true]
  constructor
  · by_cases v : log[i].did = "values"
    · have lt : j < i := by
        rcases Nat.lt_trichotomy i j with l | l | l
        · exact absurd v (before_j i hi l)
        · subst l; rw [ej, cert.1] at v; exact absurd v (by decide)
        · exact l
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨c, List.mem_take_iff_getElem.2 ⟨j, by omega, ej⟩, by simp [who, cert.1]⟩
    · simp [v]
  · by_cases n : log[i].did = "certified" ∧ log[i].what = c.what
    · -- the same name is certified again: it is about the log this time too, so no value came before
      have same : log[i].about = "rules" := by
        rcases Nat.lt_trichotomy i j with l | l | l
        · have := at_j.2
          simp only [cert.1, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
          have := this log[i] (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)
          simpa [n.1, n.2, cert.2] using this
        · subst l; rw [ej]; exact cert.2
        · have := at_i.2
          simp only [n.1, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
          have := this c (List.mem_take_iff_getElem.2 ⟨j, by omega, ej⟩)
          rw [cert.1, n.2, cert.2] at this
          exact (show "rules" = log[i].about by simpa using this).symm
      have r : isRules log[i] = true := by simp [isRules, n.1, same]
      have := at_i.1.2
      simp only [r, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      simp [this.2]
    · have : (log[i].did == "certified" && log[i].what == c.what) = false := by simpa using n
      simp [this]

/-- NO SESSION CAN BREAK THE RULES. Whatever is requested, if a challenge about the log was certified, then it holds: all nine rules were kept, and there is a true
account of the work. So the check at the end can't fail on a log that this gate let through. -/
theorem kept (more : List (String × Rule)) (requests : List Request) (c : Step) (hc : c ∈ logAfter more requests) (isR : isRules c = true) :
    ∃ work, KeptRules c.what (logAfter more requests) work := by
  have h : ∀ r ∈ gateRules, Always r.2 (logAfter more requests) := fun r hr => rules_kept more requests r (List.mem_append_left _ hr)
  simp only [gateRules, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨_, h1, h2, rulesComeFirst_of h3 hc isR, h4, h5, h6, h7, h8, h9, rfl⟩

/-- And before one was certified, no value is shown at all. -/
theorem no_values_without_rules (more : List (String × Rule)) (requests : List Request) (s : Step) (hs : s ∈ logAfter more requests) (v : s.did = "values") :
    ∃ c ∈ logAfter more requests, isRules c = true := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hs
  have := rules_kept more requests ("rulesComeFirst", someRulesFirst) (by simp [gateRules]) i hi
  simp only [someRulesFirst, e, v, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.any_eq_true] at this
  obtain ⟨c, hc, r⟩ := this.1.1
  exact ⟨c, List.mem_of_mem_take hc, r⟩

/-! ### The program -/

def readRequest (line : String) : Option Request := do
  let [how, n, who, did, what, about, before, mark] := line.splitOn "\t" | none
  let s : Step := ⟨← n.toNat?, who, did, what, about, before, mark⟩
  match how with
  | "ask" => some (.ask s)
  | "add" => some (.add s)
  | _ => none

/-- reads a request, answers it, and goes on with the log that `answerTo` gave. -/
partial def serve (more : List (String × Rule)) (log : List Step) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let (log, no) := match readRequest (line.dropEndWhile (· == '\n')).toString with
    | some r => answerTo more log r
    | none => (log, some "unreadable")
  let out ← IO.getStdout
  out.putStrLn (match no with | none => "yes" | some r => s!"no {r}")
  out.flush
  serve more log

end Organum.PROJECT
