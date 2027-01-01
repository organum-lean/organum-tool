/-! # Three rules for a run that is judged by tests

The tests can't change once the run has begun, every try is counted and told, and hidden answers stay hidden until the run is over.

`fair.py` asks this file before it does anything, and tells it what came of it. This file keeps the log. It writes a step down only if the rules allow it, and nothing can be taken out again. -/

namespace Organum.Workplace.Fair

/-- what is fixed before the run begins. A long name such as `tests` is the fingerprint of files. -/
structure Setup where
  tests   : String    -- the visible tests, and the command that runs them
  hidden  : String    -- the hidden questions and their answers
  allowed : Nat       -- how many times the hidden questions may be tried
  deriving Repr, DecidableEq

/-- what can happen in a run. -/
inductive Step where
  | fixed (setup : Setup)               -- the run begins
  | test (tests code : String)          -- the visible tests are about to run on this code
  | tested (passed : Bool)              -- what came of it
  | try_ (hidden code : String)         -- this code is about to answer the hidden questions
  | tried (right outOf : Nat)           -- how many it got right
  | failed (why : String)               -- a test or a try gave no result
  | over                                -- the run is over
  | opened                              -- the hidden questions and answers are shown
  deriving Repr, DecidableEq

def Step.isTest : Step → Bool | .test .. => true | _ => false
def Step.isTry : Step → Bool | .try_ .. => true | _ => false

/-- a test or a try has begun, and nothing was said yet about what came of it. -/
def waiting (log : List Step) : Option Step := match log.getLast? with
  | some (.test t c) => some (.test t c)
  | some (.try_ h c) => some (.try_ h c)
  | _ => none

/-- may this happen now? -/
def mayBe (log : List Step) (s : Step) : Bool := match log.head?, s with
  | none, .fixed _ => true
  | some (.fixed setup), .test tests _ => tests == setup.tests && !log.contains .over && (waiting log).isNone
  | some (.fixed setup), .try_ hidden _ => hidden == setup.hidden && !log.contains .over && (waiting log).isNone && log.countP Step.isTry < setup.allowed
  | some (.fixed _), .tested _ => (waiting log).any Step.isTest
  | some (.fixed _), .tried .. => (waiting log).any Step.isTry
  | some (.fixed _), .failed _ => (waiting log).isSome
  | some (.fixed _), .over => !log.contains .over && (waiting log).isNone
  | some (.fixed _), .opened => log.contains .over
  | _, _ => false

/-- the log after one more request: longer by it, or as it was. -/
def after (log : List Step) (s : Step) : List Step := if mayBe log s then log ++ [s] else log

/-- the log after all these requests, whoever made them and in whatever order. -/
def logOf (requests : List Step) : List Step := requests.foldl after []

/-! ## What is told with the result -/

/-- one line for each test and each try, in the order in which they began, with what came of it. -/
def told : List Step → List (Step × Option Step)
  | [] => []
  | s :: rest => if s.isTest || s.isTry then (s, rest.head?) :: told rest else told rest

/-! ## The three rules -/

/-- THE TESTS CAN'T CHANGE. Whatever is requested: each time tests were run, or hidden questions were tried, they were the ones fixed at the very beginning, and nothing was ever fixed again. -/
def TestsStayFixed : Prop := ∀ requests, logOf requests = [] ∨ ∃ setup rest, logOf requests = .fixed setup :: rest ∧
  (∀ other, .fixed other ∉ rest) ∧ (∀ tests code, .test tests code ∈ rest → tests = setup.tests) ∧ (∀ hidden code, .try_ hidden code ∈ rest → hidden = setup.hidden)

/-- EVERY TRY IS TOLD. Whatever is requested: each test and each try that began has its own line in what is told with the result, and no later request can take a line away or change the order. -/
def TriesAreTold : Prop := ∀ requests, (told (logOf requests)).map (·.1) = (logOf requests).filter (fun s => s.isTest || s.isTry) ∧
  ∀ more, (told (logOf requests)).map (·.1) <+: (told (logOf (requests ++ more))).map (·.1)

/-- NO RESULT BY ITSELF. Whatever is requested: a result is only ever written down right after the test or the try that gave it. So there is no result that isn't on a line of what is told. -/
def ResultsHaveTries : Prop := ∀ requests before s rest, logOf requests = before ++ s :: rest →
  (∀ passed, s = .tested passed → ∃ t c, before.getLast? = some (.test t c)) ∧ (∀ right outOf, s = .tried right outOf → ∃ h c, before.getLast? = some (.try_ h c))

/-- THE ANSWERS STAY HIDDEN UNTIL THE RUN IS OVER. Whatever is requested: when they are shown, the run was over before, and nothing is tested or tried after it was over. And the hidden questions were never tried more often than was allowed at the beginning. -/
def AnswersStayHidden : Prop := ∀ requests before s rest, logOf requests = before ++ s :: rest →
  (s = .opened → .over ∈ before) ∧ (s.isTest ∨ s.isTry → .over ∉ before) ∧
  ∀ setup, (logOf requests).head? = some (.fixed setup) → (logOf requests).countP Step.isTry ≤ setup.allowed

/-! ## Proofs -/

/-- every step in the log was allowed by what stood before it. -/
def Kept (log : List Step) : Prop := ∀ before s rest, log = before ++ s :: rest → mayBe before s

theorem kept_after {log : List Step} (h : Kept log) (s : Step) : Kept (after log s) := by
  unfold after; split
  · rename_i ok
    intro before t rest e
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
    · obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
      rw [← e₁, ← List.head_eq_of_cons_eq e₂]; exact ok
    · have e : log ++ [s] = (before ++ t :: rest') ++ [x] := by simpa using e
      exact h before t rest' (List.append_inj' e rfl).1
  · exact h

theorem kept_from (requests : List Step) : ∀ log, Kept log → Kept (requests.foldl after log) := by
  induction requests with
  | nil => exact fun _ h => h
  | cons s _ ih => exact fun log h => ih _ (kept_after h s)

/-- whatever is requested, every step in the log was allowed when it was written. -/
theorem kept (requests : List Step) : Kept (logOf requests) := kept_from requests [] (by intro b s r e; cases b <;> cases e)

theorem grows (requests : List Step) : ∀ log, log <+: requests.foldl after log := by
  induction requests with
  | nil => exact fun log => List.prefix_refl log
  | cons s _ ih => exact fun log => List.IsPrefix.trans (by unfold after; split; exact List.prefix_append _ _; exact List.prefix_refl _) (ih _)

theorem starts {log : List Step} (h : Kept log) : log = [] ∨ ∃ setup rest, log = .fixed setup :: rest := by
  cases log with
  | nil => exact .inl rfl
  | cons s rest =>
    have := h [] s rest rfl
    cases s <;> simp [mayBe] at this
    exact .inr ⟨_, _, rfl⟩

/-- what a step in the log after the first tells about what stood before it. -/
theorem allowed_later {setup : Setup} {rest : List Step} (h : Kept (.fixed setup :: rest)) {s : Step} (m : s ∈ rest) :
    ∃ before, mayBe (.fixed setup :: before) s := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  exact ⟨a, h (.fixed setup :: a) s b (by simp)⟩

theorem tests_stay_fixed : TestsStayFixed := by
  intro requests
  have k := kept requests
  rcases starts k with e | ⟨setup, rest, e⟩
  · exact .inl e
  · rw [e] at k
    refine .inr ⟨setup, rest, e, fun other m => ?_, fun tests code m => ?_, fun hidden code m => ?_⟩ <;>
      obtain ⟨before, ok⟩ := allowed_later k m <;> simp [mayBe] at ok
    · exact ok.1.1
    · exact ok.1.1.1

theorem told_all : ∀ log, (told log).map (·.1) = log.filter (fun s => s.isTest || s.isTry)
  | [] => rfl
  | s :: rest => by
    have ih := told_all rest
    unfold told; split <;> rename_i h <;> simp only [List.map_cons, List.filter_cons, ih, h] <;> rfl

theorem tries_are_told : TriesAreTold := by
  intro requests
  refine ⟨told_all _, fun more => ?_⟩
  rw [told_all, told_all]
  refine List.IsPrefix.filter _ ?_
  rw [logOf, logOf, List.foldl_append]; exact grows more _

theorem waiting_is {log : List Step} {s : Step} (h : waiting log = some s) : log.getLast? = some s := by
  unfold waiting at h; split at h <;> simp_all

theorem results_have_tries : ResultsHaveTries := by
  intro requests before s rest e
  have ok := kept requests before s rest e
  constructor <;> intros <;> subst s <;> unfold mayBe at ok <;> split at ok <;> simp_all [Option.any_eq_true]
  all_goals
    obtain ⟨t, w, i⟩ := ok
    have := waiting_is w
    cases t <;> simp_all [Step.isTest, Step.isTry]

theorem count_tries {setup : Setup} : ∀ n rest, rest.length = n → Kept (.fixed setup :: rest) → (Step.fixed setup :: rest).countP Step.isTry ≤ setup.allowed
  | 0, rest, e, _ => by rw [List.length_eq_zero_iff.1 e]; simp [Step.isTry]
  | n + 1, rest, e, k => by
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
    · cases e
    · have ih := count_tries n rest' (by simpa using e) (fun b s r h => k b s (r ++ [x]) (by
        rw [List.concat_eq_append, ← List.cons_append, h]; simp))
      have ok := k (.fixed setup :: rest') x [] (by simp)
      rw [List.concat_eq_append, ← List.cons_append, List.countP_append]
      cases x <;> simp_all [Step.isTry, mayBe]
      omega

theorem answers_stay_hidden : AnswersStayHidden := by
  intro requests before s rest e
  have ok := kept requests before s rest e
  refine ⟨fun h => ?_, fun h => ?_, fun setup h => ?_⟩
  · subst h; unfold mayBe at ok; split at ok <;> simp_all
  · unfold mayBe at ok; split at ok <;> simp_all [Step.isTest, Step.isTry]
  · have k := kept requests
    rcases starts k with e' | ⟨setup', rest', e'⟩
    · rw [e'] at h; cases h
    · rw [e'] at h k ⊢; cases h
      exact count_tries _ _ rfl k

end Organum.Workplace.Fair

open Organum.Workplace.Fair in
/-- a step, as `fair.py` writes it on one line. -/
def stepOf (line : String) : Option Step := match line.splitOn "\t" with
  | ["fixed", tests, hidden, n] => n.toNat?.map fun n => .fixed ⟨tests, hidden, n⟩
  | ["test", tests, code] => some (.test tests code)
  | ["tested", "passed"] => some (.tested true)
  | ["tested", "not passed"] => some (.tested false)
  | ["try", hidden, code] => some (.try_ hidden code)
  | ["tried", a, b] => do return .tried (← a.toNat?) (← b.toNat?)
  | ["failed", why] => some (.failed why)
  | ["over"] => some .over
  | ["opened"] => some .opened
  | _ => none

open Organum.Workplace.Fair in
/-- one line of what is told with the result. -/
def lineOf : Step × Option Step → String
  | (s, r) =>
    let (what, code) := match s with | .test _ c => ("tests", c) | .try_ _ c => ("hidden questions", c) | _ => ("", "")
    let came := match r with
      | some (.tested true) => "passed" | some (.tested false) => "not passed"
      | some (.tried a b) => s!"{a} of {b} right" | some (.failed why) => s!"no result: {why}" | _ => "still running, or broken off"
    s!"{what}\t{code}\t{came}"

open Organum.Workplace.Fair in
/-- answers one request per line: `yes` and it's in the log, or `no`. For `told` it gives what is told with the result, and `end`. -/
partial def loop (input output : IO.FS.Stream) (log : List Step) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let line := (line.dropEndWhile (· == '\n')).toString
  if line == "told" then
    for l in told log do output.putStrLn (lineOf l)
    output.putStrLn "end"; output.flush; loop input output log
  else
    let next := match stepOf line with | some s => after log s | none => log
    output.putStrLn (if next.length > log.length then "yes" else "no"); output.flush; loop input output next

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout) []
