/-! The rules for the work, worked out with less memory on a long log: each looks only at the kinds of steps that it asks for. Nothing about the rules changes: Lean proves here that it comes
to the same. The software puts this in front of its proof about the log. -/

/-- the rule at every step, where `seen` holds only those steps before it that the rule asks for. -/
def keptFrom (keep : Step → Bool) (rule : Rule) : List Step → List Step → Bool
  | _, [] => true
  | seen, s :: rest => rule seen s && match keep s with
    | true => keptFrom keep rule (seen ++ [s]) rest
    | false => keptFrom keep rule seen rest

theorem keptFrom_eq {keep : Step → Bool} {rule : Rule} (same : ∀ b s, rule (b.filter keep) s = rule b s) (log : List Step) : ∀ (rest : List Step) (i : Nat), log.drop i = rest →
    keptFrom keep rule ((log.take i).filter keep) rest = alwaysFrom rule log i rest
  | [], _, _ => rfl
  | s :: rest, i, e => by
    have hi : i < log.length := by
      rcases Nat.lt_or_ge i log.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at e; cases e
    rw [List.drop_eq_getElem_cons hi] at e
    injection e with e1 e2
    have t : log.take (i + 1) = log.take i ++ [s] := by rw [← e1]; exact (List.take_append_getElem hi).symm
    have := keptFrom_eq same log rest (i + 1) e2
    rw [t, List.filter_append] at this
    simp only [keptFrom, alwaysFrom, same, ← this]
    cases h : keep s <;> simp [h]

theorem always_of {keep : Step → Bool} {rule : Rule} (same : ∀ b s, rule (b.filter keep) s = rule b s) {log : List Step} (h : keptFrom keep rule [] log = true) : Always rule log := by
  have e := keptFrom_eq same log log 0 rfl
  simp only [List.take_zero, List.filter_nil] at e
  exact fun i hi => (alwaysFrom_iff rule log log 0 rfl).mp (e ▸ h) i hi (Nat.zero_le i)

/-- steps of these kinds. -/
def kinds (l : List String) (s : Step) : Bool := l.contains s.did

theorem any_kept {k q : Step → Bool} (b : List Step) (h : ∀ e, q e = true → k e = true) : (b.filter k).any q = b.any q := by
  rw [List.any_filter]; congr 1; funext e; cases hq : q e <;> simp [h e, hq]

theorem find_kept {k q : Step → Bool} (b : List Step) (h : ∀ e, q e = true → k e = true) : (b.filter k).find? q = b.find? q := by
  rw [List.find?_filter]; congr 1; funext e; cases hq : q e <;> simp [h e, hq]

/-- so Lean may use the shorter way wherever it is asked whether the rule holds. -/
def always_dec {keep : Step → Bool} {rule : Rule} (same : ∀ b s, rule (b.filter keep) s = rule b s) {log : List Step} : Decidable (Always rule log) :=
  decidable_of_iff (keptFrom keep rule [] log = true) ⟨always_of same, fun h => by
    have e := keptFrom_eq same log log 0 rfl
    simp only [List.take_zero, List.filter_nil] at e
    rw [e]; exact (alwaysFrom_iff rule log log 0 rfl).mpr fun i hi _ => h i hi⟩

theorem kept_methodFirst : ∀ b s, methodFirst (b.filter (kinds ["method"])) s = methodFirst b s := by
  intro b s; unfold methodFirst; rw [any_kept]; all_goals (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always methodFirst log) := always_dec kept_methodFirst

theorem kept_testedBeforeReal : ∀ b s, testedBeforeReal (b.filter (kinds ["tested"])) s = testedBeforeReal b s := by
  intro b s; unfold testedBeforeReal; rw [any_kept]; all_goals (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always testedBeforeReal log) := always_dec kept_testedBeforeReal

theorem kept_sameAfterReal : ∀ b s, sameAfterReal (b.filter (kinds ["finished"])) s = sameAfterReal b s := by
  intro b s; unfold sameAfterReal; rw [any_kept]; all_goals (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always sameAfterReal log) := always_dec kept_sameAfterReal

theorem kept_samplesStayOut : ∀ b s, samplesStayOut (b.filter (kinds ["sample", "used"])) s = samplesStayOut b s := by
  intro b s; unfold samplesStayOut; rw [any_kept, any_kept] <;> (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always samplesStayOut log) := always_dec kept_samplesStayOut

theorem kept_valuesAfterCertifying : ∀ b s, valuesAfterCertifying (b.filter (kinds ["opens", "certified"])) s = valuesAfterCertifying b s := by
  intro b s; unfold valuesAfterCertifying
  have inner : ∀ a : String, (b.filter (kinds ["opens", "certified"])).any (fun c => c.did == "certified" && c.what == a) = b.any fun c => c.did == "certified" && c.what == a := by
    intro a; rw [any_kept]; intro e he; simp at he; simp [kinds, he]
  simp only [inner]; rw [any_kept]; intro e he; simp at he; simp [kinds, he]
/-- the same with the newest step first. A long row of additions at the end goes too deep for Lean's kernel once there are some thousand of them. -/
def keptBack (keep : Step → Bool) (rule : Rule) : List Step → List Step → Bool
  | _, [] => true
  | seen, s :: rest => rule seen s && match keep s with
    | true => keptBack keep rule (s :: seen) rest
    | false => keptBack keep rule seen rest

theorem keptBack_eq {keep : Step → Bool} {rule : Rule} (turned : ∀ b s, rule b.reverse s = rule b s) : ∀ rest seen : List Step, keptBack keep rule seen.reverse rest = keptFrom keep rule seen rest
  | [], _ => rfl
  | s :: rest, seen => by
    have one := keptBack_eq (keep := keep) turned rest seen
    have two := keptBack_eq (keep := keep) turned rest (seen ++ [s])
    rw [List.reverse_append] at two
    simp only [keptBack, keptFrom, turned]
    cases h : keep s
    · simp [one]
    · simpa using congrArg (rule seen s && ·) two

/-- for a rule that doesn't ask in which order the steps before came. -/
def always_back {keep : Step → Bool} {rule : Rule} (same : ∀ b s, rule (b.filter keep) s = rule b s) (turned : ∀ b s, rule b.reverse s = rule b s) {log : List Step} : Decidable (Always rule log) :=
  have e : keptBack keep rule [] log = keptFrom keep rule [] log := keptBack_eq turned log []
  decidable_of_iff (keptBack keep rule [] log = true) (by
    rw [e]; refine ⟨always_of same, fun h => ?_⟩
    have f := keptFrom_eq same log log 0 rfl
    simp only [List.take_zero, List.filter_nil] at f
    rw [f]; exact (alwaysFrom_iff rule log log 0 rfl).mpr fun i hi _ => h i hi)

theorem turned_valuesAfterCertifying : ∀ b s, valuesAfterCertifying b.reverse s = valuesAfterCertifying b s := by
  intro b s; unfold valuesAfterCertifying; simp only [List.any_reverse]
instance (priority := high) (log : List Step) : Decidable (Always valuesAfterCertifying log) := always_back kept_valuesAfterCertifying turned_valuesAfterCertifying

theorem all_kept {k q : Step → Bool} (b : List Step) (h : ∀ e, q e = false → k e = true) : (b.filter k).all q = b.all q := by
  rw [List.all_filter]; congr 1; funext e; cases hq : q e <;> simp [h e, hq]

theorem filter_kept {k q : Step → Bool} (b : List Step) (h : ∀ e, q e = true → k e = true) : (b.filter k).filter q = b.filter q := by
  rw [List.filter_filter]; congr 1; funext e; cases hq : q e <;> simp [h e, hq]

theorem kept_allFixedFirst : ∀ b s, allFixedFirst (b.filter (kinds ["list", "listed", "certified"])) s = allFixedFirst b s := by
  intro b s; unfold allFixedFirst
  have inner : ∀ a : String, (b.filter (kinds ["list", "listed", "certified"])).any (fun c => c.did == "certified" && c.what == a) = b.any fun c => c.did == "certified" && c.what == a := by
    intro a; rw [any_kept]; intro e he; simp at he; simp [kinds, he]
  simp only [inner]; rw [filter_kept]
  · cases (b.filter (·.did == "list")).getLast? with
    | none => rfl
    | some l => simp only []; rw [all_kept]; intro e he; simp at he; simp [kinds, he]
  · intro e he; simp at he; simp [kinds, he]
instance (priority := high) (log : List Step) : Decidable (Always allFixedFirst log) := always_dec kept_allFixedFirst

/-! What the log says about the work, counted among the steps of the right kind only. -/

theorem count_kept (log : List Step) (d : String) (q : Step → Bool) : (log.filter fun s => s.did == d && q s) = (log.filter (·.did == d)).filter q := by
  rw [List.filter_filter]; congr 1; funext e; exact Bool.and_comm _ _

/-- the challenges certified too late, where `seen` holds the values shown before. -/
def lateFrom : List Step → List Step → List String
  | _, [] => []
  | seen, s :: rest => match s.did == "opens" && seen.any (·.what == s.what), s.did == "values" with
    | true, true => s.about :: lateFrom (seen ++ [s]) rest
    | true, false => s.about :: lateFrom seen rest
    | false, true => lateFrom (seen ++ [s]) rest
    | false, false => lateFrom seen rest

theorem lateFrom_eq (log : List Step) : ∀ (rest : List Step) (i : Nat), log.drop i = rest →
    (((rest.zipIdx i).filter fun (s, i) => s.did == "opens" && (log.take i).any fun e => e.did == "values" && e.what == s.what).map (·.1.about)) = lateFrom ((log.take i).filter (·.did == "values")) rest
  | [], _, _ => rfl
  | s :: rest, i, e => by
    have hi : i < log.length := by
      rcases Nat.lt_or_ge i log.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at e; cases e
    rw [List.drop_eq_getElem_cons hi] at e
    injection e with e1 e2
    have t : log.take (i + 1) = log.take i ++ [s] := by rw [← e1]; exact (List.take_append_getElem hi).symm
    have ih := lateFrom_eq log rest (i + 1) e2
    rw [t, List.filter_append] at ih
    have a : ((log.take i).filter (·.did == "values")).any (·.what == s.what) = (log.take i).any fun e => e.did == "values" && e.what == s.what := by rw [List.any_filter]
    simp only [List.zipIdx_cons, List.filter_cons, lateFrom, a]
    cases h1 : (s.did == "opens" && (log.take i).any fun e => e.did == "values" && e.what == s.what) <;> cases h2 : s.did == "values" <;> simp [h2] at ih ⊢ <;> exact ih

theorem late_fast (log : List Step) : lateIn log = once (lateFrom [] log) := by
  unfold lateIn; rw [lateFrom_eq log log 0 rfl]; rfl

theorem tries_fast (log : List Step) (c : String) : triesIn log c = (((log.filter (·.did == "answer")).filter (·.what == c)).length, ((log.filter (·.did == "accepted")).filter (·.what == c)).length) := by
  unfold triesIn; rw [count_kept, count_kept]

theorem programs_fast (log : List Step) : programsIn log = (once ((log.filter (·.did == "program")).map (·.about))).map fun p =>
    (p, ((log.filter (·.did == "program")).filter (·.about == p)).length, ((log.filter (·.did == "real run")).filter (·.about == p)).length, ((log.filter (·.did == "finished")).filter (·.about == p)).length) := by
  unfold programsIn; simp only [count_kept]

theorem work_parts {a a' : Nat} {b b' : List (String × Nat × Nat)} {c c' d d' : List String} {e e' : List (String × Nat × Nat × Nat)} {f f' : List String} {g g' : String}
    (h : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g') : (⟨a, b, c, d, e, f, g⟩ : Work) = ⟨a', b', c', d', e', f', g'⟩ := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

/-! And the rules for a team. -/

theorem paper_kept {l : List String} (hl : "begins" ∈ l) (b : List Step) (w : String) : paperOf (b.filter (kinds l)) w = paperOf b w := by
  unfold paperOf; rw [find_kept]; intro e he; simp at he; simp [kinds, he, hl]

theorem checker_kept {l : List String} (hl : "checks" ∈ l) (b : List Step) (w : String) : isChecker (b.filter (kinds l)) w = isChecker b w := by
  unfold isChecker; rw [any_kept]; intro e he; simp at he; simp [kinds, he, hl]

theorem while_kept {k o d : Step → Bool} (ho : ∀ e, o e = true → k e = true) (hd : ∀ e, d e = true → k e = true) : ∀ l : List Step,
    ((l.filter k).takeWhile fun e => !o e).any d = (l.takeWhile fun e => !o e).any d
  | [] => rfl
  | e :: l => by
    have ih := while_kept ho hd l
    cases hk : k e
    · have a : o e = false := by cases h : o e; rfl; simp [ho e h] at hk
      have b : d e = false := by cases h : d e; rfl; simp [hd e h] at hk
      simp [hk, a, b, ih]
    · cases a : o e <;> simp [hk, a, ih]

theorem kept_onePaperEach : ∀ b s, onePaperEach (b.filter (kinds ["begins", "checks", "paper"])) s = onePaperEach b s := by
  intro b s; unfold onePaperEach; rw [any_kept]; simp only [paper_kept, checker_kept, List.mem_cons, true_or, or_true]; all_goals (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always onePaperEach log) := always_dec kept_onePaperEach

theorem kept_checkerIsFresh : ∀ b s, checkerIsFresh (b.filter (kinds ["begins", "checks"])) s = checkerIsFresh b s := by
  intro b s; unfold checkerIsFresh; simp only [paper_kept, checker_kept, List.mem_cons, true_or, or_true]
instance (priority := high) (log : List Step) : Decidable (Always checkerIsFresh log) := always_dec kept_checkerIsFresh

theorem kept_onlyCheckersCertify : ∀ b s, onlyCheckersCertify (b.filter (kinds ["checks", "certify"])) s = onlyCheckersCertify b s := by
  intro b s; unfold onlyCheckersCertify; rw [any_kept]; simp only [checker_kept, List.mem_cons, true_or]; all_goals (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always onlyCheckersCertify log) := always_dec kept_onlyCheckersCertify

theorem kept_treeByPapers : ∀ b s, treeByPapers (b.filter (kinds ["begins", "method"])) s = treeByPapers b s := by
  intro b s; unfold treeByPapers; simp only [paper_kept, List.mem_cons, true_or]; rw [any_kept, any_kept] <;> (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always treeByPapers log) := always_dec kept_treeByPapers

theorem kept_objectionsHold : ∀ b s, objectionsHold (b.filter (kinds ["objects", "draft"])) s = objectionsHold b s := by
  intro b s; unfold objectionsHold; simp only []
  rw [any_kept, ← List.filter_reverse, while_kept] <;> (intro e he; simp at he; simp [kinds, he])
instance (priority := high) (log : List Step) : Decidable (Always objectionsHold log) := always_dec kept_objectionsHold

theorem kept_ownQuestions : ∀ b s, ownQuestions (b.filter (kinds ["begins", "method"])) s = ownQuestions b s := by
  intro b s; unfold ownQuestions; simp only [paper_kept, List.mem_cons, true_or]
  have all : ∀ q : Step → Bool, (∀ e, q e = false → kinds ["begins", "method"] e = true) → (b.filter (kinds ["begins", "method"])).all q = b.all q := by
    intro q h; rw [List.all_filter]; congr 1; funext e; cases hq : q e <;> simp [h e, hq]
  rw [all, any_kept, any_kept]
  all_goals intro e he; simp at he; simp [kinds, he]
instance (priority := high) (log : List Step) : Decidable (Always ownQuestions log) := always_dec kept_ownQuestions

/-! And the order of the papers. -/

theorem drop_kept {k p : Step → Bool} (h : ∀ e, p e = true → k e = true) : ∀ l : List Step, (l.filter k).dropWhile (fun e => !p e) = (l.dropWhile fun e => !p e).filter k
  | [] => rfl
  | e :: l => by
    have ih := drop_kept h l
    cases hk : k e
    · have a : p e = false := by cases x : p e; rfl; simp [h e x] at hk
      simp [hk, a, ih]
    · cases a : p e <;> simp [hk, a, ih]

theorem below_kept {l : List String} (hl : "rests on" ∈ l) (b : List Step) (p : String) : below (b.filter (kinds l)) p = below b p := by
  unfold below; rw [filter_kept]; intro e he; simp at he; simp [kinds, he, hl]

theorem handed_kept {l : List String} (hl : "hands on" ∈ l) (b : List Step) (p : String) : handedOn (b.filter (kinds l)) p = handedOn b p := by
  unfold handedOn; rw [any_kept]; intro e he; simp at he; simp [kinds, he, hl]

theorem kept_bottomUp : ∀ b s, bottomUp (b.filter (kinds ["rests on", "hands on", "begins", "method", "list"])) s = bottomUp b s := by
  intro b s; unfold bottomUp
  have m : ∀ e : Step, (e.did == "method" && e.what == s.what) = true → kinds ["rests on", "hands on", "begins", "method", "list"] e = true := by intro e he; simp at he; simp [kinds, he]
  have l : ∀ e : Step, (e.did == "list") = true → kinds ["rests on", "hands on", "begins", "method", "list"] e = true := by intro e he; simp at he; simp [kinds, he]
  have hand : handedOn (b.filter (kinds ["rests on", "hands on", "begins", "method", "list"])) = handedOn b := by funext p; exact handed_kept (by simp) b p
  have drop2 := drop_kept l b.reverse
  have drop1 := drop_kept m b.reverse
  rw [List.filter_reverse] at drop1 drop2
  simp only [paper_kept, below_kept, hand, List.mem_cons, true_or, or_true]
  congr 1
  · congr 1
    congr 1
    rw [drop1]
    cases h : b.reverse.dropWhile fun e => !(e.did == "method" && e.what == s.what) with
    | nil => rfl
    | cons plan earlier =>
      have hp := List.head?_dropWhile_not (fun e : Step => !(e.did == "method" && e.what == s.what)) b.reverse
      rw [h] at hp; simp only [List.head?_cons] at hp
      have hk := m plan (by simpa using hp)
      have he : handedOn (earlier.filter (kinds ["rests on", "hands on", "begins", "method", "list"])) = handedOn earlier := by funext p; exact handed_kept (by simp) earlier p
      simp only [List.filter_cons, hk, ite_true, he]
  · congr 1
    have n : (fun e : Step => e.did != "list") = fun e => !(e.did == "list") := by funext e; rfl
    rw [n, drop2, any_kept]
    intro e he; simp at he; simp [kinds, he]
instance (priority := high) (log : List Step) : Decidable (Always bottomUp log) := always_dec kept_bottomUp

theorem kept_looksFirst : ∀ b s, looksFirst (b.filter (kinds ["hands on", "looks"])) s = looksFirst b s := by
  intro b s; unfold looksFirst
  rw [← List.filter_reverse, find_kept]
  intro e he; simp at he; rcases he with h | h <;> simp [kinds, h]
instance (priority := high) (log : List Step) : Decidable (Always looksFirst log) := always_dec kept_looksFirst
