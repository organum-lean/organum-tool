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

end Organum.PROJECT

def main : IO Unit := Organum.PROJECT.serve Organum.PROJECT.teamRules []
