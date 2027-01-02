/-! Follows `Gate.lean`, in a project where each paper has an AI of its own: the rules of `Team.lean` are kept too. -/

namespace Organum.PROJECT

def teamRules : List (String × Rule) := [
  ("onePaperEach", onePaperEach), ("leadOnlyDirects", leadOnlyDirects), ("ownQuestions", ownQuestions), ("treeByPapers", treeByPapers),
  ("checkerIsFresh", checkerIsFresh), ("onlyCheckersCertify", onlyCheckersCertify), ("objectionsHold", objectionsHold), ("bottomUp", bottomUp), ("looksFirst", looksFirst)]

/-- NO SESSION CAN BREAK THE RULES OF A TEAM. Whatever is requested, once a person certified `OneWorkerEach` and a tree was accepted, it holds for the log. -/
theorem team_kept (requests : List Request) (c : Step) (hc : c ∈ logAfter teamRules requests) (isR : isRules c = true) (name : c.what = "OneWorkerEach")
    (accepted : papersIn (logAfter teamRules requests) ≠ []) : ∃ work team papers, OneWorkerEach (logAfter teamRules requests) work team papers := by
  obtain ⟨work, k⟩ := kept teamRules requests c hc isR
  have h : ∀ r ∈ teamRules, Always r.2 (logAfter teamRules requests) := fun r hr => rules_kept teamRules requests r (List.mem_append_right _ hr)
  simp only [teamRules, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨work, _, _, name ▸ k, h1, h2, h3, h4, h5, h6, h7, h8, h9, accepted, rfl, rfl⟩

/-! What these rules ask about is kept ready too, so a long log stays quick. -/

theorem ask_paper {kinds : List String} (log : List Step) (w : String) (h : "begins" ∈ kinds) : paperOf (ofKinds kinds log) w = paperOf log w := by
  simp only [paperOf]; rw [ask_find (by simp +contextual [h])]

theorem ask_checker {kinds : List String} (log : List Step) (w : String) (h : "checks" ∈ kinds) : isChecker (ofKinds kinds log) w = isChecker log w := by
  simp only [isChecker]; rw [ask_any (by simp +contextual [h])]

theorem takeWhile_ofKinds {kinds : List String} {p : Step → Bool} (h : ∀ e, p e = false → e.did ∈ kinds) : ∀ log, (ofKinds kinds log).takeWhile p = ofKinds kinds (log.takeWhile p)
  | [] => rfl
  | e :: rest => by
    have ih := takeWhile_ofKinds h rest
    simp only [ofKinds] at ih ⊢
    by_cases k : e.did ∈ kinds <;> cases q : p e <;> simp_all

theorem dropWhile_ofKinds {kinds : List String} {p : Step → Bool} (h : ∀ e, p e = false → e.did ∈ kinds) : ∀ log, (ofKinds kinds log).dropWhile p = ofKinds kinds (log.dropWhile p)
  | [] => rfl
  | e :: rest => by
    have ih := dropWhile_ofKinds h rest
    simp only [ofKinds] at ih ⊢
    by_cases k : e.did ∈ kinds <;> cases q : p e <;> simp_all

theorem ofKinds_reverse (kinds : List String) (log : List Step) : (ofKinds kinds log).reverse = ofKinds kinds log.reverse := List.filter_reverse.symm

theorem ask_below {kinds : List String} (log : List Step) (paper : String) (h : "rests on" ∈ kinds) : below (ofKinds kinds log) paper = below log paper := by
  simp only [below]; rw [ask_filter (by simp +contextual [h])]

theorem ask_handedOn {kinds : List String} (log : List Step) (h : "hands on" ∈ kinds) : handedOn (ofKinds kinds log) = handedOn log := by
  funext paper; simp only [handedOn]; rw [ask_any (by simp +contextual [h])]

theorem teamRules_narrow : ∀ r ∈ teamRules, Narrow r.2 := by
  have paper (d : String) (log : List Step) (w : String) : paperOf (ofKinds (askedAbout d) log) w = paperOf log w := ask_paper log w (by simp [askedAbout])
  have checker (d : String) (log : List Step) (w : String) : isChecker (ofKinds (askedAbout d) log) w = isChecker log w := ask_checker log w (by simp [askedAbout])
  simp only [teamRules, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro log s
  · by_cases d : s.did = "begins"
    · simp only [onePaperEach, paper, checker]; rw [ask_any (by simp +contextual [askedAbout, d])]
    · simp [onePaperEach, paper, checker, bne_iff_ne.2 d]
  · rfl
  · by_cases m : s.did = "method"
    · simp only [ownQuestions, paper]; rw [ask_all (by simp +contextual [askedAbout, m])]; simp [m]
    · by_cases d : s.did = "answer"
      · simp only [ownQuestions, paper]
        rw [ask_any (p := fun e => e.did == "method" && e.what == s.what && _) (by simp +contextual [askedAbout, d]), ask_any (by simp +contextual [askedAbout, d])]; simp [d]
      · simp [ownQuestions, bne_iff_ne.2 m, bne_iff_ne.2 d]
  · simp only [treeByPapers, paper]
    rw [ask_any (by simp +contextual [askedAbout])]
    by_cases d : s.did = "hangs"
    · rw [ask_any (by simp +contextual [askedAbout, d])]
    · simp [bne_iff_ne.2 d]
  · simp only [checkerIsFresh, paper, checker]
  · simp only [onlyCheckersCertify, checker]
    by_cases d : s.did = "certified"
    · rw [ask_any (by simp +contextual [askedAbout, d])]
    · simp [bne_iff_ne.2 d]
  · by_cases d : s.did = "certify"
    · simp only [objectionsHold]
      rw [ask_any (by simp +contextual [askedAbout, d]), show (ofKinds (askedAbout s.did) log).reverse = ofKinds (askedAbout s.did) log.reverse from List.filter_reverse.symm,
        takeWhile_ofKinds (by simp +contextual [askedAbout, d]), ask_any (by simp +contextual [askedAbout, d])]
    · simp [objectionsHold, bne_iff_ne.2 d]
  · simp only [bottomUp, paper]
    by_cases m : s.did = "method"
    · rw [ask_below _ _ (by simp [askedAbout, m]), ask_handedOn _ (by simp [askedAbout, m])]; simp [m]
    · by_cases l : s.did = "listed"
      · rw [ofKinds_reverse, dropWhile_ofKinds (by simp +contextual [askedAbout, l])]
        cases e : log.reverse.dropWhile fun e => !(e.did == "method" && e.what == s.what) with
        | nil => simp [l, ofKinds]
        | cons plan earlier =>
          have at_plan := List.head_dropWhile_not (fun e : Step => !(e.did == "method" && e.what == s.what)) (l := log.reverse) (by rw [e]; simp)
          have kept : ofKinds (askedAbout s.did) (plan :: earlier) = plan :: ofKinds (askedAbout s.did) earlier := by
            simp only [e, List.head_cons] at at_plan; simp [ofKinds, askedAbout, l, show plan.did = "method" by simp_all]
          simp only [kept]
          have b (paper : String) : below (ofKinds (askedAbout s.did) log) paper = below log paper := ask_below log paper (by simp [askedAbout, l])
          simp only [b]; rw [ask_handedOn earlier (by simp [askedAbout, l])]; simp [l]
      · by_cases j : s.did = "joins"
        · rw [ofKinds_reverse, dropWhile_ofKinds (p := (·.did != "list")) (by simp +contextual [askedAbout, j]), ask_any (by simp +contextual [askedAbout, j])]; simp [j]
        · simp [bne_iff_ne.2 m, bne_iff_ne.2 l, bne_iff_ne.2 j]
  · by_cases d : s.did = "draft"
    · simp only [looksFirst]; rw [ofKinds_reverse, ask_find (by simp +contextual [askedAbout, d, or_imp])]
    · simp [looksFirst, bne_iff_ne.2 d]

end Organum.PROJECT


def main : IO Unit := Organum.PROJECT.serve Organum.PROJECT.teamRules Organum.PROJECT.teamRules_narrow
