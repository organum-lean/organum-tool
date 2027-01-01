import Organum.Core
import PROJECT.Workflow

/-! A separate AI for each paper, as rules that Lean checks on the log. One AI, the lead, says which papers there are and puts the tree together. Every paper
has workers of its own: each is an AI that starts with an empty memory, is given one paper, and passes on only Lean. A worker's id comes from Claude Code and not from an AI. -/

namespace Organum.PROJECT

/-- the paper that this worker was given, or nothing. -/
def paperOf (before : List Step) (worker : String) : String :=
  ((before.find? fun e => e.did == "begins" && e.who == "software" && e.what == worker).map (·.about)).getD ""

/-- the one who did this step is a worker: not the lead, who stands in the log as "AI", nor the person, nor the software. -/
def Step.byWorker (s : Step) : Bool := s.who != "AI" && s.who != "person" && s.who != "software"

/-- this one was started as a checker. -/
def isChecker (before : List Step) (who : String) : Bool := before.any fun e => e.did == "checks" && e.who == "software" && e.what == who

/-- a worker is given a paper only once, so it never has a second one. The lead named that paper before. Nobody works without a paper, except a checker. -/
def onePaperEach : Rule := fun before s =>
  (s.did != "begins" || (paperOf before s.what == "" && s.about != "" && before.any fun e => e.who == "AI" && e.did == "paper" && e.what == s.about)) &&
  (!s.byWorker || paperOf before s.who != "" || isChecker before s.who)

/-- the lead does none of the work on a paper: it searches, opens, cuts and enters nothing, runs no program and plans no question. -/
def leadOnlyDirects : Rule := fun _ s =>
  s.who != "AI" || !["search", "open", "shape", "fetch", "sentences", "quote", "starts", "record", "program", "run", "sample", "form", "method"].contains s.did

/-- a question belongs to the paper whose worker planned it, and only a worker of that paper answers it. The lead answers only what no worker planned: the tree. -/
def ownQuestions : Rule := fun before s =>
  (s.did != "method" || (s.byWorker && before.all fun e => !(e.did == "method" && e.what == s.what) || paperOf before e.who == paperOf before s.who)) &&
  (s.did != "answer" || if s.byWorker then before.any fun e => e.did == "method" && e.what == s.what && paperOf before e.who == paperOf before s.who
    else !before.any fun e => e.did == "method" && e.what == s.what)

/-- every paper in the accepted tree had a worker, and every question that hangs in the tree from a sentence of a paper was planned by a worker of that paper. -/
def treeByPapers : Rule := fun before s =>
  (s.did != "in tree" || before.any fun e => e.did == "begins" && e.about == s.what) &&
  (s.did != "hangs" || before.any fun e => e.did == "method" && e.what == s.what && paperOf before e.who == s.about)

/-- a checker is an AI that did none of the work: it starts with an empty memory, never has a paper, and makes and answers nothing. -/
def checkerIsFresh : Rule := fun before s =>
  (s.did != "checks" || paperOf before s.what == "") && (s.did != "begins" || !isChecker before s.what) &&
  (!["draft", "method", "answer", "record", "quote", "sentences", "program", "run", "starts", "sample", "fetch", "search", "paper", "list"].contains s.did || !isChecker before s.who)

/-- a question that an AI certifies was read and certified by a checker, never by the lead or a worker. -/
def onlyCheckersCertify : Rule := fun before s =>
  (!["certify", "objects"].contains s.did || isChecker before s.who) &&
  (s.did != "certified" || s.who == "person" || before.any fun e => e.did == "certify" && e.what == s.what)

/-- once a checker has said what is wrong with a question, no checker certifies it before something was written anew. So nobody can ask one checker after another until one agrees. -/
def objectionsHold : Rule := fun before s =>
  s.did != "certify" || let objection := fun (e : Step) => e.did == "objects" && e.what == s.what
    !before.any objection || (before.reverse.takeWhile fun e => !objection e).any (·.did == "draft")

/-- the papers that this one rests on, as far as it was said before. -/
def below (before : List Step) (paper : String) : List String := (before.filter fun e => e.did == "rests on" && e.what == paper).map (·.about)

/-- a worker of this paper has handed on its result, or said that there is none. -/
def handedOn (before : List Step) (paper : String) : Bool := before.any fun e => e.did == "hands on" && e.what == paper

/-- FROM THE BOTTOM UP. A question of a paper is planned only after each paper that it rests on has handed on its result. If it turns out later that a paper rests on a further one, its questions are planned
again after that one is done, or they can't be listed. In the accepted tree no sentence rests on another paper unless that was said before the last list of questions. -/
def bottomUp : Rule := fun before s =>
  (s.did != "hands on" || paperOf before s.who == s.what) &&
  (s.did != "method" || (below before (paperOf before s.who)).all (handedOn before)) &&
  (s.did != "listed" || match before.reverse.dropWhile fun e => !(e.did == "method" && e.what == s.what) with
    | [] => false
    | plan :: earlier => (below before (paperOf before plan.who)).all (handedOn earlier)) &&
  (s.did != "joins" || (before.reverse.dropWhile (·.did != "list")).any fun e => e.did == "rests on" && e.what == s.what && e.about == s.about)

/-- a worker writes Lean only after it looked at the definitions that are there, and again once another paper has handed on something. It doesn't say that it used them. -/
def looksFirst : Rule := fun before s =>
  s.did != "draft" || !s.byWorker || match before.reverse.find? fun e => e.did == "hands on" && e.who != s.who || e.did == "looks" && e.who == s.who with
    | some e => e.did == "looks"
    | none => false

/-- every paper that was worked on, with its workers. -/
def teamIn (log : List Step) : List (String × List String) :=
  (once ((log.filter (·.did == "begins")).map (·.about))).map fun p => (p, (log.filter fun s => s.did == "begins" && s.about == p).map (·.what))

/-- the papers in the tree, as the software wrote them down when Lean accepted it. -/
def papersIn (log : List Step) : List String := once ((log.filter (·.did == "in tree")).map (·.what))

/-- ONE WORKER FOR EACH PAPER. The log keeps all the rules of `HowIWorked`. A tree was accepted, and every paper in it had at least one AI of its own, which worked on no other paper. The lead did
none of the work on the papers. Each question was planned and answered by workers of the paper it belongs to.
The work went from the bottom up: a question was planned only after the papers below had handed on their results, and each worker looked at the definitions that were there before it wrote its own.
WHO CHECKS THE QUESTIONS. Whoever certifies this leaves every later question to another AI, a checker. It starts with an empty memory, did none of the work, sees no value of a hidden table, and
certifies each question or says what is wrong with it. Then it isn't certified before something was written anew. A question stands as certified by an AI and never by a person. `team` lists every paper with its workers, and `papers` those in the tree.
It rests on the software that wrote the log, and on Claude Code, which says who asks for each step. It doesn't say that the workers are different models, that what one paper hands to the next is
right, that no concept is defined twice, that a checker overlooked nothing, or that nothing was said between them: the software keeps what the lead told each worker and what it reported back, in trace/workers. -/
def OneWorkerEach (log : List Step) (work : Work) (team : List (String × List String)) (papers : List String) : Prop :=
  KeptRules "OneWorkerEach" log work ∧ Always onePaperEach log ∧ Always leadOnlyDirects log ∧ Always ownQuestions log ∧ Always treeByPapers log ∧
  Always checkerIsFresh log ∧ Always onlyCheckersCertify log ∧ Always objectionsHold log ∧ Always bottomUp log ∧ Always looksFirst log ∧
  papers ≠ [] ∧ papers = papersIn log ∧ team = teamIn log

instance (log : List Step) (work : Work) (team papers) : Decidable (OneWorkerEach log work team papers) := by unfold OneWorkerEach; infer_instance

/-! Each rule refuses a made-up log. -/

/-- a line of a made-up log. -/
def step_ (who did what : String) (about : String := "") : Step := ⟨1, who, did, what, about, "", ""⟩

example : Refuses onePaperEach [step_ "AI" "paper" "P", step_ "AI" "paper" "Q", step_ "software" "begins" "w1" "P", step_ "software" "begins" "w1" "Q"] := by decide +kernel
example : Refuses onePaperEach [step_ "software" "begins" "w1" "P"] := by decide +kernel
example : Refuses onePaperEach [step_ "w1" "open" "a"] := by decide +kernel
example : Refuses leadOnlyDirects [step_ "AI" "open" "a"] := by decide +kernel
example : Refuses ownQuestions [step_ "AI" "method" "Q1"] := by decide +kernel
example : Refuses ownQuestions [step_ "software" "begins" "w1" "P", step_ "software" "begins" "w2" "Q", step_ "w1" "method" "Q1", step_ "w2" "answer" "Q1"] := by decide +kernel
example : Refuses ownQuestions [step_ "software" "begins" "w1" "P", step_ "w1" "method" "Q1", step_ "AI" "answer" "Q1"] := by decide +kernel
example : Refuses treeByPapers [step_ "software" "begins" "w1" "P", step_ "software" "in tree" "Q"] := by decide +kernel
example : Refuses treeByPapers [step_ "software" "begins" "w1" "P", step_ "w1" "method" "Q1", step_ "software" "hangs" "Q1" "Q"] := by decide +kernel

example : Refuses checkerIsFresh [step_ "software" "begins" "w1" "P", step_ "software" "checks" "w1"] := by decide +kernel
example : Refuses checkerIsFresh [step_ "software" "checks" "c1", step_ "software" "begins" "c1" "P"] := by decide +kernel
example : Refuses checkerIsFresh [step_ "software" "checks" "c1", step_ "c1" "draft" "Ask"] := by decide +kernel
example : Refuses onlyCheckersCertify [step_ "AI" "certify" "Q1"] := by decide +kernel
example : Refuses onlyCheckersCertify [step_ "AI" "certified" "Q1"] := by decide +kernel
example : Refuses objectionsHold [step_ "software" "checks" "c1", step_ "w1" "draft" "Ask", step_ "c1" "objects" "Q1", step_ "software" "checks" "c2", step_ "c2" "certify" "Q1"] := by decide +kernel
example : Always objectionsHold [step_ "software" "checks" "c1", step_ "c1" "objects" "Q1", step_ "w1" "draft" "Ask", step_ "software" "checks" "c2", step_ "c2" "certify" "Q1"] := by decide +kernel

/-- a made-up log in which the paper Q rests on P. -/
def two : List Step := [step_ "AI" "paper" "Q", step_ "AI" "paper" "P", step_ "AI" "rests on" "Q" "P", step_ "software" "begins" "q1" "Q", step_ "software" "begins" "p1" "P"]
example : Refuses bottomUp (two ++ [step_ "q1" "method" "Q1"]) := by decide +kernel
example : Refuses bottomUp (two ++ [step_ "q1" "hands on" "P"]) := by decide +kernel
example : Refuses bottomUp [step_ "software" "begins" "q1" "Q", step_ "software" "begins" "p1" "P", step_ "q1" "method" "Q1", step_ "AI" "rests on" "Q" "P", step_ "p1" "hands on" "P", step_ "AI" "listed" "Q1" "1"] := by decide +kernel
example : Refuses bottomUp (two ++ [step_ "AI" "joins" "Q" "P"]) := by decide +kernel
example : Always bottomUp (two ++ [step_ "p1" "hands on" "P", step_ "q1" "method" "Q1", step_ "AI" "list" "1", step_ "AI" "listed" "Q1" "1", step_ "software" "joins" "Q" "P"]) := by decide +kernel
example : Refuses looksFirst [step_ "q1" "draft" "Ask"] := by decide +kernel
example : Refuses looksFirst [step_ "q1" "looks" "-", step_ "p1" "hands on" "P", step_ "q1" "draft" "Ask"] := by decide +kernel

/-- What it means, for any log: no worker was ever given two papers. -/
theorem never_two_papers {log : List Step} (h : Always onePaperEach log) (i j : Nat) (hi : i < j) (hj : j < log.length)
    (a : log[i].did = "begins") (b : log[j].did = "begins") (s : log[i].who = "software") (same : log[i].what = log[j].what) : False := by
  have hn := h j hj
  have hm : log[i] ∈ log.take j := List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
  have hk := h i (by omega)
  simp only [onePaperEach, b, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hn
  have none : paperOf (log.take j) log[j].what = "" := by simpa using hn.1.1.1
  simp only [onePaperEach, a, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hk
  have some_ : ∃ e, (log.take j).find? (fun e => e.did == "begins" && e.who == "software" && e.what == log[j].what) = some e := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]; exact ⟨_, hm, by simp [a, s, same]⟩
  obtain ⟨e, he⟩ := some_
  have : e.about = "" := by simpa [paperOf, he] using none
  obtain ⟨k, hk', hek⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he)
  have hp := List.find?_some he
  have hl : k < log.length := by simp at hk'; omega
  have hr := h k hl
  have : log[k] = e := by simpa using hek
  simp_all [onePaperEach]

end Organum.PROJECT
