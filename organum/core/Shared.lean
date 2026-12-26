import Organum.Core

import Shown

/-!
# Shared

What Organum decides about work that people share: when a project may be published, when somebody else's may be used, who may
take something back, and what then happens to what rests on it. The tool and the check on GitHub bring the facts; every answer
comes from here. The theorems say what an answer means.

Taken on trust, since Lean can't see it: that what an author declares is true; what the check found; what GitHub's attestation
says; who owns an entry, who is an admin and which entries rest on which; and that a removed file is really gone. In a repository
of their own, owners can delete whenever they like. Whoever uses it then sees a missing record.
-/

namespace Organum.Platform

/-! ## Publish -/

/-- what an author declares about a publication. Lean sees only that it was said. -/
structure Declared where
  /-- the licence others may use it under. -/
  licence : String
  /-- the author may share everything in it. -/
  mayShare : Bool
  /-- no record in it is about an individual person. -/
  noIndividuals : Bool
  /-- nothing in it belongs to the closed topics. -/
  noClosedTopics : Bool
  deriving Repr, DecidableEq

/-- a project that somebody wants to publish: what the check found, and what the author declares. -/
structure Publication where
  /-- the author's number. -/
  number : String
  /-- everything the check found wrong. -/
  errors : List String
  /-- what each of its declarations rests on. -/
  certificates : List Certificate
  /-- how each of its records came in. -/
  intakes : List Intake
  /-- the author's declarations, if they were made. -/
  declared : Option Declared

/-- the axioms of Lean itself, the only ones allowed. -/
def leansAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- whether a declaration rests on no axiom but Lean's own. -/
def proved (k : Certificate) : Bool := k.axioms.all leansAxioms.contains

/-- whether a record leaves nothing blank about how it came in. -/
def complete (i : Intake) : Bool := [i.source, i.entered, i.route, i.submitter].all (!·.isEmpty)

/-- why something is not accepted from an author, if it is not. -/
def Declared.refusal (d : Declared) : Option String :=
  if d.licence.isEmpty = true then some "say which licence others may use it under"
  else if d.mayShare = false then some "the author does not declare the right to share it"
  else if d.noIndividuals = false then some "the author does not declare that no record is about an individual person"
  else if d.noClosedTopics = false then some "the author does not declare that it stays out of the closed topics"
  else none

/-- why a project may not be published, if it may not. -/
def Publication.refusal (c : Publication) : Option String :=
  if c.errors ≠ [] then some ("the check found something wrong: " ++ "; ".intercalate c.errors)
  else if ¬ ∀ k ∈ c.certificates, proved k = true then some "a proof assumes something that is not proved"
  else if ¬ ∀ i ∈ c.intakes, complete i = true then some "a record does not say how it came in"
  else if ¬ ∀ i ∈ c.intakes, i.submitter = c.number then some "a record carries somebody else's number"
  else match c.declared with
    | none => some "the author has not made the declarations"
    | some d => d.refusal

/-- a project may be published exactly when the check found nothing wrong, no proof has an axiom but Lean's own, every record
    says how it came in and carries its author's number, and the author made every declaration. -/
theorem published_means (c : Publication) : c.refusal = none ↔
    c.errors = [] ∧ (∀ k ∈ c.certificates, proved k = true) ∧
    (∀ i ∈ c.intakes, complete i = true ∧ i.submitter = c.number) ∧
    ∃ d, c.declared = some d ∧ d.licence.isEmpty = false ∧
      d.mayShare = true ∧ d.noIndividuals = true ∧ d.noClosedTopics = true := by
  unfold Publication.refusal Declared.refusal
  constructor
  · intro h; repeat' split at h
    all_goals simp_all
  · rintro ⟨a, b, e, d, f, g⟩; simp_all

/-! ## Use -/

/-- what GitHub's signature says about a published file. -/
structure Attestation where
  /-- the check that ran, with its version. -/
  check : String
  /-- the kind of computer it ran on. -/
  computer : String
  /-- the fingerprint of the file that passed. -/
  digest : String
  /-- the number of the repository it ran in. -/
  repository : String
  /-- the number of the account that owns the repository. -/
  account : String
  deriving Repr, DecidableEq

/-- a published file that somebody wants to use. -/
structure Offer where
  /-- the Organum number its records carry. -/
  number : String
  /-- its fingerprint as it was received. -/
  digest : String
  /-- what is signed about it, if a valid signature came with it. -/
  attestation : Option Attestation
  deriving Repr, DecidableEq

/-- what a person's computer goes by. -/
structure Policy where
  /-- the versions of Organum's own check. -/
  checks : List String
  /-- the repositories that Organum blocks; nothing if the list could not be read. -/
  blocked : Option (List String)
  /-- the account behind each number that was used before. -/
  accounts : List (String × String)
  /-- the numbers whose work the person uses. -/
  allowed : List String
  deriving Repr, DecidableEq

/-- the only computers whose word is taken: GitHub's own, since anyone can bring one of theirs. -/
def githubs : String := "github-hosted"

/-- why a file may not be used, whoever asks. -/
def Policy.doubt (p : Policy) (o : Offer) : Option String :=
  match o.attestation, p.blocked with
  | none, _ => some "it has no valid attestation, so nothing shows that Organum's check passed"
  | some a, blocked =>
    if a.check ∉ p.checks then some "it was signed by another check than Organum's own"
    else if a.computer ≠ githubs then some "its check did not run on GitHub's own computers"
    else if a.digest ≠ o.digest then some "it is not the file that was checked"
    else if ∃ x ∈ p.accounts, x.1 = o.number ∧ x.2 ≠ a.account then some "its number belongs to another account here"
    else match blocked with
      | none => some "the blocklist could not be read, so nothing new is taken in"
      | some l => if a.repository ∈ l then some "Organum blocks this repository" else none

/-- why a file may not be used in this person's work, if it may not. -/
def Policy.refusal (p : Policy) (o : Offer) : Option String :=
  (p.doubt o).or (if o.number ∈ p.allowed then none else some "you have not allowed work with this number yet")

/-- what is used was allowed by the person, and is the very file that Organum's own check passed on GitHub's computers, from a
    repository that isn't blocked and the account that its number always stood for. -/
theorem used_means {p : Policy} {o : Offer} (h : p.refusal o = none) : o.number ∈ p.allowed ∧
    ∃ a, o.attestation = some a ∧ a.check ∈ p.checks ∧ a.computer = githubs ∧ a.digest = o.digest ∧
      (∀ c, (o.number, c) ∈ p.accounts → c = a.account) ∧ ∃ l, p.blocked = some l ∧ a.repository ∉ l := by
  rw [Policy.refusal, Option.or_eq_none_iff] at h
  obtain ⟨h, g⟩ := h
  refine ⟨by simpa using g, ?_⟩
  unfold Policy.doubt at h
  split at h
  · cases h
  · next a e =>
    repeat' split at h
    all_goals first | cases h | skip
    next h1 h2 h3 h4 _ l hl hb =>
    refine ⟨a, e, by simpa using h1, by simpa using h2, by simpa using h3, fun c hc => ?_, l, hl, hb⟩
    exact Decidable.not_not.mp fun hn => h4 ⟨_, hc, rfl, hn⟩

/-! ## Take back -/

/-- an entry that people share. -/
structure Item where
  name : String
  /-- the number of who entered it. -/
  owner : String
  /-- every record it rests on, by whatever way. -/
  on : List String
  /-- why it is wrong, if somebody who may say so did. -/
  wrong : Option String
  /-- whether its owner withdrew it: it stays readable, for no new use. -/
  withdrawn : Bool
  deriving Repr, DecidableEq

/-- the only reasons to erase an entry. -/
inductive Ground where
  | personal
  | dangerous
  | illegal
  | notTheirs
  deriving Repr, DecidableEq

/-- the same in words. -/
def Ground.words : Ground → String
  | .personal => "it was about an individual person"
  | .dangerous => "it was dangerous"
  | .illegal => "it was illegal"
  | .notTheirs => "its author had no right to share it"

/-- a way to take an entry back. -/
inductive Removal where
  | mark (why : String)
  | withdraw (why : String)
  | delete (why : String)
  | erase (why : Ground)
  deriving Repr, DecidableEq

/-- what stays public of a removal. -/
structure Notice where
  who : String
  time : String
  /-- the entry; left out of an erasure, since a name is made from the content and could confirm a guess. -/
  item : Option String
  did : String
  why : String
  deriving Repr, DecidableEq

/-- what is shared, and every removal so far. -/
structure Library where
  items : List Item
  notices : List Notice
  admins : List String
  deriving Repr, DecidableEq

/-- whether somebody else's entry rests on this one. -/
def Library.usedByOthers (l : Library) (i : Item) : Bool := l.items.any fun j => j.owner != i.owner && j.on.contains i.name

/-- why somebody may not take this entry back in this way, if they may not. -/
def Library.refusal (l : Library) (who : String) (i : Item) : Removal → Option String
  | .mark why =>
    if who ≠ i.owner ∧ who ∉ l.admins then some "only its owner or an admin may say that it is wrong"
    else if why.isEmpty = true then some "say why" else none
  | .withdraw why =>
    if who ≠ i.owner then some "only its owner may withdraw it"
    else if why.isEmpty = true then some "say why" else none
  | .delete why =>
    if who ≠ i.owner then some "only its owner may delete it"
    else if l.usedByOthers i = true then some "somebody else's work rests on it: withdraw it, or ask an admin to erase it"
    else if why.isEmpty = true then some "say why" else none
  | .erase _ => if who ∉ l.admins then some "only an admin may erase" else none

/-- the notice that a removal leaves. -/
def Removal.notice (who time name : String) : Removal → Notice
  | .mark why => ⟨who, time, some name, "marked as wrong", why⟩
  | .withdraw why => ⟨who, time, some name, "withdrawn", why⟩
  | .delete why => ⟨who, time, some name, "deleted", why⟩
  | .erase why => ⟨who, time, none, "erased", why.words⟩

/-- what is left of the entry, if anything. -/
def Removal.leaves (i : Item) : Removal → Option Item
  | .mark why => some { i with wrong := some why }
  | .withdraw _ => some { i with withdrawn := true }
  | .delete _ | .erase _ => none

/-- take an entry back, or say why not. -/
def Library.remove (l : Library) (who time name : String) (r : Removal) : Except String Library :=
  match l.items.find? (·.name == name) with
  | none => .error "there is no such entry"
  | some i =>
    match l.refusal who i r with
    | some why => .error why
    | none => .ok { l with
        items := l.items.filterMap fun j => if j.name = name then r.leaves j else some j
        notices := l.notices ++ [r.notice who time name] }

/-- the records among these that no longer stand: missing, wrong or withdrawn. -/
def Library.fallen (l : Library) (records : List String) : List String :=
  records.filter fun r => !(l.items.any fun i => i.name == r && i.wrong.isNone && !i.withdrawn)

/-- what a removal that went ahead did. -/
theorem removed {l l' : Library} {who time name : String} {r : Removal} (h : l.remove who time name r = .ok l') :
    ∃ i ∈ l.items, i.name = name ∧ l.refusal who i r = none ∧ l'.admins = l.admins ∧
      l'.items = (l.items.filterMap fun j => if j.name = name then r.leaves j else some j) ∧
      l'.notices = l.notices ++ [r.notice who time name] := by
  unfold Library.remove at h
  split at h
  · cases h
  · next i e =>
    split at h
    · cases h
    · next ok =>
      injection h with h
      subst h
      exact ⟨i, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, ok, rfl, rfl, rfl⟩

/-- only its owner or an admin takes an entry back. -/
theorem by_owner_or_admin {l l' : Library} {who time name : String} {r : Removal} (h : l.remove who time name r = .ok l') :
    ∃ i ∈ l.items, i.name = name ∧ (who = i.owner ∨ who ∈ l.admins) := by
  obtain ⟨i, hi, hn, ok, _⟩ := removed h
  refine ⟨i, hi, hn, ?_⟩
  cases r <;> simp only [Library.refusal] at ok <;> repeat' split at ok
  all_goals first | cases ok | skip
  all_goals by_cases e : who = i.owner
  all_goals first | exact .inl e | exact .inr (by simp_all)

/-- an owner's deletion takes nothing away that somebody else's entry rests on. -/
theorem delete_spares_others {l l' : Library} {who time name why : String} (h : l.remove who time name (.delete why) = .ok l') :
    ∀ j ∈ l.items, name ∈ j.on → j.owner = who := by
  obtain ⟨i, _, hn, ok, _⟩ := removed h
  intro j hj hon
  simp only [Library.refusal] at ok
  repeat' split at ok
  all_goals first | cases ok | skip
  next h1 h2 _ =>
  have := h2
  simp only [Library.usedByOthers, List.any_eq_true, not_exists, not_and, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have := this j hj
  simp only [Decidable.not_not] at h1
  by_cases e : j.owner = i.owner
  · rw [e, h1]
  · exact absurd (List.contains_iff_mem.mpr (hn ▸ hon)) (this e)

/-- only an admin erases, and the notice says nothing of what it was: it is the same whatever the entry's name. -/
theorem erase_by_admin {l l' : Library} {who time name : String} {g : Ground} (h : l.remove who time name (.erase g) = .ok l') :
    who ∈ l.admins ∧ (∀ i ∈ l'.items, i.name ≠ name) ∧ l'.notices = l.notices ++ [⟨who, time, none, "erased", g.words⟩] := by
  obtain ⟨i, _, _, ok, _, items, notes⟩ := removed h
  refine ⟨?_, ?_, notes⟩
  · simp only [Library.refusal] at ok
    split at ok
    · cases ok
    · next h => exact Decidable.not_not.mp h
  · intro j hj e
    rw [items, List.mem_filterMap] at hj
    obtain ⟨k, _, hk⟩ := hj
    split at hk
    · cases hk
    · injection hk with hk; next hne => exact hne (hk ▸ e)

/-- every removal leaves one notice, and takes none away. -/
theorem notices_stay {l l' : Library} {who time name : String} {r : Removal} (h : l.remove who time name r = .ok l') :
    l'.notices = l.notices ++ [r.notice who time name] := by
  obtain ⟨_, _, _, _, _, _, notes⟩ := removed h
  exact notes

/-- an entry that a removal doesn't name stays as it is, and none is added. -/
theorem others_unchanged {l l' : Library} {who time name : String} {r : Removal} (h : l.remove who time name r = .ok l')
    {j : Item} (hj : j.name ≠ name) : j ∈ l'.items ↔ j ∈ l.items := by
  obtain ⟨_, _, _, _, _, items, _⟩ := removed h
  rw [items, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, e⟩
    split at e
    · next hn =>
      exact absurd (by cases r <;> simp only [Removal.leaves] at e <;> first | (cases e; done) | (cases e; exact hn)) hj
    · injection e with e; exact e ▸ hk
  · intro hm; exact ⟨j, hm, by simp [hj]⟩

/-- nothing is shown with a check mark while a record it rests on is missing, wrong or withdrawn. -/
theorem shown_means_standing {l : Library} {f : Found} (h : (shown (l.fallen f.records) f).holds = true) :
    ∀ r ∈ f.records, ∃ i ∈ l.items, i.name = r ∧ i.wrong = none ∧ i.withdrawn = false := by
  intro r hr
  have := (holds_means h).2.2 r hr
  simp only [Library.fallen, List.mem_filter, hr, true_and, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at this
  obtain ⟨i, hi, ⟨a, b⟩, c⟩ := this
  exact ⟨i, hi, a, b, by simpa using c⟩

end Organum.Platform
