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

/-- what the gate does with one request: the log afterwards, and the rule that forbids the step. -/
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

/-! ### Without reading the whole log for each step

A rule asks only about a few kinds of earlier steps. The program keeps those ready, so that a long log is as quick as a short one. The proofs say that this comes to the same. A new rule that asks about other kinds needs them in `askedAbout`; without them its proof fails, and the gate doesn't start. -/

/-- the kinds of earlier steps that the rules ask about when a step of this kind is requested. -/
def askedAbout (did : String) : List String := "begins" :: "checks" :: match did with
  | "values" => ["certified", "opens", "list", "listed"]
  | "certified" => ["certified", "values", "left", "certify"]
  | "listed" | "method" => ["method", "rests on", "hands on"]
  | "answer" | "hangs" => ["method"]
  | "joins" => ["list", "rests on"]
  | "draft" => ["looks", "hands on"]
  | "real run" => ["tested"]
  | "program" => ["finished"]
  | "used" => ["sample"]
  | "sample" => ["used"]
  | "begins" => ["paper"]
  | "certify" => ["objects", "draft"]
  | _ => []

/-- the steps of these kinds, in their order. -/
def ofKinds (kinds : List String) (log : List Step) : List Step := log.filter fun e => kinds.contains e.did

/-- the rule asks about no other kinds than `askedAbout` says. -/
def Narrow (rule : Rule) : Prop := ∀ log s, rule (ofKinds (askedAbout s.did) log) s = rule log s

/-- the log, and beside it the steps of those kinds that are asked about. -/
structure Held where
  log   : Array Step
  ready : List (List String × Array Step)
  true_ : ∀ r ∈ ready, r.2.toList = ofKinds r.1 log.toList

def Held.nothing : Held where
  log := #[]
  ready := ["values", "certified", "method", "answer", "joins", "draft", "real run", "program", "used", "sample", "begins", "certify", ""].map fun did => (askedAbout did, #[])
  true_ := by intro r hr; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr; rfl

def Held.push (h : Held) (s : Step) : Held where
  log := h.log.push s
  ready := h.ready.map fun (kinds, steps) => (kinds, if kinds.contains s.did then steps.push s else steps)
  true_ := by
    intro r hr
    obtain ⟨⟨kinds, steps⟩, hq, rfl⟩ := List.mem_map.1 hr
    have := h.true_ _ hq
    simp only [ofKinds] at this
    by_cases k : s.did ∈ kinds <;> simp [ofKinds, List.filter_append, k, this]

def Held.ofKinds (h : Held) (kinds : List String) : List Step := match h.ready.find? (·.1 == kinds) with
  | some r => r.2.toList
  | none => Organum.PROJECT.ofKinds kinds h.log.toList

theorem Held.ofKinds_eq (h : Held) (kinds : List String) : h.ofKinds kinds = Organum.PROJECT.ofKinds kinds h.log.toList := by
  simp only [Held.ofKinds]; split
  · rename_i r e
    have k : r.1 = kinds := by simpa using List.find?_some e
    rw [h.true_ r (List.mem_of_find?_eq_some e), k]
  · rfl

/-- `forbids`, from what is kept ready. -/
def Held.forbids (more : List (String × Rule)) (h : Held) (s : Step) : Option String :=
  if s.n == h.log.size + 1 && s.before == ((h.log.back?.map (·.mark)).getD "start") then
    let log := h.ofKinds (askedAbout s.did)
    ((gateRules.tail ++ more).find? fun r => !r.2 log s).map (·.1)
  else some "nothingMissing"

/-- `answerTo`, from what is kept ready. The program below runs this function. -/
def Held.answerTo (more : List (String × Rule)) (h : Held) : Request → Held × Option String
  | .ask s => (h, h.forbids more s)
  | .add s => match h.forbids more s with
    | none => (h.push s, none)
    | some r => (h, some r)

theorem ask_any {kinds : List String} {log : List Step} {p : Step → Bool} (h : ∀ e, p e = true → e.did ∈ kinds) : (ofKinds kinds log).any p = log.any p := by
  rw [ofKinds, List.any_filter]; congr 1; funext e
  cases k : p e <;> simp; exact h e k

theorem ask_all {kinds : List String} {log : List Step} {p : Step → Bool} (h : ∀ e, p e = false → e.did ∈ kinds) : (ofKinds kinds log).all p = log.all p := by
  rw [ofKinds, List.all_filter]; congr 1; funext e
  cases k : p e <;> simp; exact h e k

theorem ask_find {kinds : List String} {log : List Step} {p : Step → Bool} (h : ∀ e, p e = true → e.did ∈ kinds) : (ofKinds kinds log).find? p = log.find? p := by
  rw [ofKinds, List.find?_filter]; congr 1; funext e
  cases k : p e <;> simp; exact h e k

theorem ask_filter {kinds : List String} {log : List Step} {p : Step → Bool} (h : ∀ e, p e = true → e.did ∈ kinds) : (ofKinds kinds log).filter p = log.filter p := by
  rw [ofKinds, List.filter_filter]; congr 1; funext e
  cases k : p e <;> simp; exact h e k

theorem gateRules_narrow : ∀ r ∈ gateRules.tail, Narrow r.2 := by
  simp only [gateRules, List.tail_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro log s
  · by_cases d : s.did = "values"
    · simp only [valuesAfterCertifying, d]
      rw [ask_any (by simp +contextual [askedAbout])]; congr 2; funext e; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [valuesAfterCertifying, bne_iff_ne.2 d]
  · by_cases v : s.did = "values"
    · simp only [someRulesFirst, v]
      rw [ask_any (p := isRules) (by simp +contextual [askedAbout, isRules])]; simp [isRules, v]
    · by_cases d : s.did = "certified"
      · simp only [someRulesFirst, d]
        rw [ask_any (p := fun e => e.did == "values") (by simp +contextual [askedAbout]), ask_all (by simp +contextual [askedAbout])]; simp
      · simp [someRulesFirst, isRules, bne_iff_ne.2 v, bne_iff_ne.2 d, beq_eq_false_iff_ne.2 d]
  · by_cases d : s.did = "certified"
    · simp only [onlyIfLeft, d]; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [onlyIfLeft, bne_iff_ne.2 d]
  · by_cases d : s.did = "values"
    · simp only [allFixedFirst, d]
      rw [ask_filter (by simp +contextual [askedAbout])]; congr 1; split
      · rfl
      · rw [ask_all (by simp +contextual [askedAbout])]; congr 1; funext e; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [allFixedFirst, bne_iff_ne.2 d]
  · by_cases d : s.did = "listed"
    · simp only [methodFirst, d]; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [methodFirst, bne_iff_ne.2 d]
  · by_cases d : s.did = "real run"
    · simp only [testedBeforeReal, d]; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [testedBeforeReal, bne_iff_ne.2 d]
  · by_cases d : s.did = "program"
    · simp only [sameAfterReal, d]; rw [ask_any (by simp +contextual [askedAbout])]
    · simp [sameAfterReal, bne_iff_ne.2 d]
  · by_cases u : s.did = "used"
    · simp only [samplesStayOut, u]; rw [ask_any (by simp +contextual [askedAbout])]; simp
    · by_cases d : s.did = "sample"
      · simp only [samplesStayOut, d]; rw [ask_any (p := fun e => e.did == "used" && _) (by simp +contextual [askedAbout])]; simp
      · simp [samplesStayOut, bne_iff_ne.2 u, bne_iff_ne.2 d]

theorem Held.forbids_eq (more : List (String × Rule)) (narrow : ∀ r ∈ more, Narrow r.2) (h : Held) (s : Step) :
    h.forbids more s = Organum.PROJECT.forbids more h.log.toList s := by
  have all : ∀ r ∈ gateRules.tail ++ more, Narrow r.2 := by
    intro r hr
    rcases List.mem_append.1 hr with m | m
    · exact gateRules_narrow r m
    · exact narrow r m
  have same : (gateRules.tail ++ more).find? (fun r => !r.2 (h.ofKinds (askedAbout s.did)) s) = (gateRules.tail ++ more).find? fun r => !r.2 h.log.toList s := by
    rw [h.ofKinds_eq]
    generalize gateRules.tail ++ more = rules at all
    induction rules with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.find?_cons, all r List.mem_cons_self h.log.toList s, ih fun q hq => all q (List.mem_cons_of_mem _ hq)]
  have first : (s.n == h.log.size + 1 && s.before == ((h.log.back?.map (·.mark)).getD "start")) = nothingMissing h.log.toList s := by
    simp [nothingMissing]
  have whole : Organum.PROJECT.forbids more h.log.toList s = ((("nothingMissing", nothingMissing) :: (gateRules.tail ++ more)).find? fun r => !r.2 h.log.toList s).map (·.1) := rfl
  simp only [Held.forbids, same, first, whole, List.find?_cons]
  cases nothingMissing h.log.toList s <;> rfl

/-- The program gives the answers that `answerTo` gives, and holds the same log. So all that is proved above holds for it. -/
theorem Held.answerTo_eq (more : List (String × Rule)) (narrow : ∀ r ∈ more, Narrow r.2) (h : Held) (q : Request) :
    ((h.answerTo more q).1.log.toList, (h.answerTo more q).2) = Organum.PROJECT.answerTo more h.log.toList q := by
  cases q with
  | ask s => simp [Held.answerTo, Organum.PROJECT.answerTo, h.forbids_eq more narrow]
  | add s =>
    simp only [Held.answerTo, Organum.PROJECT.answerTo, h.forbids_eq more narrow]
    cases Organum.PROJECT.forbids more h.log.toList s <;> simp [Held.push]

/-- After any requests, the log that the program holds is `logAfter`. -/
theorem Held.logAfter_eq (more : List (String × Rule)) (narrow : ∀ r ∈ more, Narrow r.2) (requests : List Request) :
    (requests.foldl (fun h q => (h.answerTo more q).1) Held.nothing).log.toList = logAfter more requests := by
  suffices ∀ h : Held, (requests.foldl (fun h q => (h.answerTo more q).1) h).log.toList = requests.foldl (fun log q => (Organum.PROJECT.answerTo more log q).1) h.log.toList from this _
  induction requests with
  | nil => exact fun _ => rfl
  | cons q _ ih => intro h; rw [List.foldl_cons, List.foldl_cons, ih, ← h.answerTo_eq more narrow q]

/-! ### The program -/

def readRequest (line : String) : Option Request := do
  let [how, n, who, did, what, about, before, mark] := line.splitOn "\t" | none
  let s : Step := ⟨← n.toNat?, who, did, what, about, before, mark⟩
  match how with
  | "ask" => some (.ask s)
  | "add" => some (.add s)
  | _ => none

/-- reads a request, answers it, and goes on with the log that it then holds. Further rules come with a proof that they ask about nothing that isn't kept ready. -/
partial def serve (more : List (String × Rule)) (narrow : ∀ r ∈ more, Narrow r.2) (held : Held := .nothing) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let (held, no) := match readRequest (line.dropEndWhile (· == '\n')).toString with
    | some r => held.answerTo more r
    | none => (held, some "unreadable")
  let out ← IO.getStdout
  out.putStrLn (match no with | none => "yes" | some r => s!"no {r}")
  out.flush
  serve more narrow held

end Organum.PROJECT
