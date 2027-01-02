# organum: work locally first

A command-line tool for working on Organum entries on your own machine. You enter data, write
claims, check everything, and publish once you're done, in a repository of your own. Others can then
use your work in theirs, and see whose records everything rests on.

On Windows, in PowerShell:

```
powershell -ExecutionPolicy ByPass -c "irm https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.ps1 | iex"
```

On macOS and Linux:

```
curl -LsSf https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.sh | sh
```

This also installs [Lean](https://lean-lang.org/install/) and [uv](https://docs.astral.sh/uv/) if you don't have them ([other ways](GUIDE.md#install)).
Then open a new terminal. The first command also compiles the platform's Lean program, once.

## Try it

```
organum new Ponds --called "Your name"
cd Ponds
organum check
```

The new project holds a small example: frogs counted by ear (`data/counts.csv`), three claims about them
(`Ponds/Claims.lean`), and a Python function that follows a Lean definition (`analysis.py`).

```
✓ data      1 record matches its file
✓ proofs    3 claims hold
✓ software  analysis.py: mean and mean agree on 1 recorded and 200 made-up inputs

Claims, and the records each rests on:
  Ponds.twenty_visits: counts
  Ponds.mean_frogs: counts
  Ponds.more_in_rain: counts
```

**Now correct a number.** Say that 4 frogs were heard on the south pond's dry visit, and not 3: in `data/counts.csv`, change `south,3,0` to `south,4,0`. Then:

```
organum record
organum check
```

You see what no longer holds, and what still does:

```
✓ data      1 record matches its file
✗ counts was corrected. Of the 3 claims resting on it:
  ✓ 1 still holds: Ponds.more_in_rain
        in words: more frogs were heard on the rainy visits than on the dry ones.
  ✗ 2 are false now:
    Ponds.mean_frogs (Ponds/Claims.lean, line 14) says:
        in words: five frogs were heard per visit on average.
        mean frogs = 5
      but
        mean frogs is 21/4
    Ponds.twenty_visits (Ponds/Claims.lean, line 16) says:
        in words: twenty visits like these would bring a hundred frogs.
        20 * mean frogs = 100
      but
        20 * mean frogs is 105
```

**[The guide](GUIDE.md)** covers the rest: starting a paper from its claims, adding data and claims, certifying challenges, checking their answers and putting them to use, linking software, correcting mistakes, publishing, using what others published,
and what isn't switched on yet.

## Bring in your data

```
organum record ~/Downloads/spring.csv                       # a file from anywhere
organum record https://...                                  # a public source
organum record --typed                                      # rows you type
organum record smith2020.pdf --ask "the means in table 2"   # a paper or picture, read by an AI you connected
```

You see every row before it is entered, the original is kept, and the record says if an AI read it. No AI is built in:
[connect any](GUIDE.md#connect-your-ai), with a command on your computer or with an address and your key.

## With Claude Code

```
/plugin install organum --marketplace organum-lean/claude-connector
```

Ask for something in plain words, certify the Lean with `/organum:certify`, and the check runs by itself. [More](GUIDE.md#use-it-with-claude-code).

## The platform is Lean

This repository holds only what is not in [Organum](https://github.com/organum-lean/Organum). The rest is used
from there, at the commit named in `organum/core/lakefile.toml`:

* `Organum/Platform.lean` says what a user can do, when it is allowed, and what it makes public. The program
  every command asks is compiled from it and the five files below. All are [proposed as entries](https://github.com/organum-lean/Organum/pull/5).
* `Organum/PlatformShown.lean` says what a reader is told about a statement and when it may have a check mark.
* `Organum/PlatformEntry.lean` says what must be known before data becomes a record, and what the record says about how it came in.
  Proved: what is entered has a source, somebody was asked to look, and the original is kept of what was fetched or read by an AI; a record an AI read names it.
* `Organum/PlatformTrust.lean` says when an answer is refused because of whose records it rests on.
  Proved: an accepted answer rests only on records of the people, and from the sources, that the challenge allows.
* `Organum/PlatformDecide.lean` makes the last decision about an answer, for `organum answer` and again for every `organum check`.
  Proved: for an answer it accepts, the challenge is certified as it is now, Lean accepts a proof of exactly that, and whatever the proof leads to, in any number of steps,
  an axiom is one of Lean's three and a record is listed, isn't marked as wrong and is one that the challenge allows. A search that missed something gives no answer at all.
* `Organum/PlatformShared.lean` says what may be published, what may be used, who may take what back, and what then still stands.
  Proved: what is used is the very file that Organum's own check passed, from somebody you allowed; nothing has a check mark while a record it rests on is wrong, withdrawn or gone;
  an owner's deletion never takes away what somebody else's work rests on, in a shared library.
* `scripts/Entries.lean` reads what your files declare, and which records each claim rests on.
* `scripts/check.py` has Organum's rules for the text of an answer.

Proved in the platform's rules:

* an action adds one step to the log and changes no earlier one;
* no step of the log becomes public unless its author publishes it, and no later step hides it again;
* what is published is exactly the files last checked, and that check passed;
* a published record that its author retracted has its retraction public too;
* a retraction reaches every standing claim that rests on the record.

Certifying challenges and comparing records with their sources are not among these rules yet. They are kept as files in the project.
For answers, Lean's kernel says whether the proof is one (`organum/Judge.lean`), and then checks it independently, written out as text and from nothing (`reread` in `organum/challenges.py`), and `organum/Proof.lean` reads from the compiled files what is behind it. What passed that independent check before on the same computer, word for word, is granted below a new answer (`organum/checked.py`). `organum check` grants nothing and checks all of it again.

Not proved, and so trusted: the short Lean scripts that read the compiled files; the Python around it, which reads files, hashes them, keeps the log in
`.organum/log.jsonl`, runs Lean and Git, and prints; Lean's compiler; and your disk, since you can edit
your own log before you publish.

The log is yours. It stays on your machine and out of Git. `organum publish` publishes your files and nothing from
the log. If you marked a record as wrong, readers are told.

## Working on the code

The Python files have one layout, which GitHub checks: `pipx run ruff==0.17.8 format .` makes it, and `pipx run ruff==0.17.8 check .` finds common mistakes.
`python test.py` tries the commands on small projects, `python large.py` on large made-up ones, and `python cases/run.py python -m organum.case` the cases that every program following the rules must answer.
