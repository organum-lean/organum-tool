import Organum.Core

/-!
# What a tool promises for one way by which an AI does something, one row per promise

Written by `organum record` from `data/promises.csv`; edit that file, not this one.
-/

namespace Organum.Workplace

/-- one row of `promises`: tool, way, keeps, limit, why. -/
structure PromisesRow where
  tool  : String
  way   : String
  keeps : String
  limit : Option Nat
  why   : String
  deriving Repr, DecidableEq

/-- What a tool promises for one way by which an AI does something, one row per promise (16 rows). Came from a person: put together by Claude from its tries with Claude Code 2.1.358 and from the documentation of Claude Code and OpenRouter. Nobody looked at it before it was entered. Checked by the tool when it was entered: 16 rows with 5 cells each; no column mixes numbers and text; 15 empty cells, entered as unknown. Not checked: identifiers, since nobody named a column that identifies a row; the values against their source. -/
def promises : Record (List PromisesRow) :=
  { value :=
   [⟨"Claude Code's sandbox", "program", "hidden", none, "Tried on 1 Jan 2027 with Claude Code 2.1.358 and a made-up key: a program that reads the key's file gets a stand-in"⟩,
    ⟨"Claude Code's sandbox", "program", "free", none, "A program pays nothing without reaching a host, and hosts are ways of their own"⟩,
    ⟨"Claude Code's sandbox", "otherWeb", "hidden", none, "Tried the same day: a host that wasn't named is refused"⟩,
    ⟨"Claude Code's sandbox", "otherWeb", "free", none, "As above: the host is refused"⟩,
    ⟨"Claude Code's sandbox", "outside", "hidden", none, "Tried the same day: a program that asks to run outside the sandbox runs inside it. Not tried: programs of Windows started from WSL, and files left behind for Git or for other programs to run later"⟩,
    ⟨"Claude Code's sandbox", "outside", "free", none, "As above"⟩,
    ⟨"Claude Code's rules for files", "files", "hidden", none, "Tried the same day: Claude can't open the key's file. Copies of the key in other files aren't covered"⟩,
    ⟨"Claude Code's rules for files", "files", "free", none, "Opening and writing files pays nothing"⟩,
    ⟨"Claude Code's rules for files", "settings", "hidden", none, "Tried the same day: Claude can't write the settings files. That changes to them show no key is from the documentation"⟩,
    ⟨"Claude Code's rules for files", "settings", "free", none, "As above"⟩,
    ⟨"Claude Code's own web tools", "fetch", "hidden", none, "Not tried: they take an address and have no key, by the documentation"⟩,
    ⟨"Claude Code's own web tools", "fetch", "free", none, "Not tried: they don't get this key"⟩,
    ⟨"OpenRouter", "web", "hidden", none, "By its documentation an answer shows only the first and last characters of a key. Not tried with a real key"⟩,
    ⟨"OpenRouter", "web", "capped", some 2000000, "The limit of 2 dollars set on the key, if it never starts anew. Its documentation doesn't say whether requests that run at the same time can go a little over. Not tried"⟩,
    ⟨"The person", "helpers", "hidden", none, "Only the person knows which hooks, servers and plug-ins are installed. Nothing stops these from reading the key"⟩,
    ⟨"The person", "helpers", "free", none, "As above"⟩],
    intake := { source := "sha256:211931e5a1842dbee5546cf500fce1978bf463d8891a4f2f4e9a1219656cc074", entered := "2027-01-01",
                route := "person: put together by Claude from its tries with Claude Code 2.1.358 and from the documentation of Claude Code and OpenRouter. Nobody looked at it before it was entered", submitter := "124fb8a3dc6c9bbb339499585a4dd225" } }

end Organum.Workplace
