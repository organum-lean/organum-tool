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

The new project holds a small example: frogs counted by ear (`data/counts.csv`), one claim about them
(`Ponds/Claims.lean`), and a Python function that follows a Lean definition (`analysis.py`).

```
✓ data      1 records match their files
✓ proofs    1 claims hold
✓ software  analysis.py: mean and mean agree on 1 recorded and 200 made-up inputs

Claims, and the records each rests on:
  Ponds.mean_frogs: counts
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
/plugin install organum --marketplace organum-lean/organum-tool
```

Ask for something in plain words, certify the Lean with `/organum:certify`, and the check runs by itself. [More](GUIDE.md#use-it-with-claude-code).

## The platform is Lean

This repository holds only what is not in [Organum](https://github.com/organum-lean/Organum). The rest is used
from there, at the commit named in `organum/core/lakefile.toml`:

* `Organum/Platform.lean` says what a user can do, when it is allowed, and what it makes public. The program
  every command asks is compiled from it and the four files below. All are [proposed as entries](https://github.com/organum-lean/Organum/pull/5).
* `Organum/PlatformShown.lean` says what a reader is told about a statement and when it may have a check mark.
* `Organum/PlatformEntry.lean` says what must be known before data becomes a record, and what the record says about how it came in.
  Proved: what is entered has a source, somebody was asked to look, and the original is kept of what was fetched or read by an AI; a record an AI read names it.
* `Organum/PlatformTrust.lean` says when an answer is refused because of whose records it rests on.
  Proved: an accepted answer rests only on records of the people, and from the sources, that the challenge allows.
* `Organum/PlatformShared.lean` says what may be published, what may be used, who may take what back, and what then still stands.
  Proved: what is used is the very file that Organum's own check passed, from somebody you allowed; nothing has a check mark while a record it rests on is wrong, withdrawn or gone;
  an owner's deletion never takes away what somebody else's work rests on, in a shared library.
* `scripts/Entries.lean` reads what your files declare, and which records each claim rests on.
* `scripts/check.py` is what `organum push` runs, from Organum's latest version.

Proved in the platform's rules:

* an action adds one step to the log and changes no earlier one;
* no step of the log is published without a push, and no later step hides it again;
* a push is of exactly the files last checked, and that check passed;
* a published record that its author retracted has its retraction public too;
* a retraction reaches every standing claim that rests on the record.

Certifying challenges, comparing records with their sources and checking answers are not among these rules yet. The first two
are kept as files in the project, and for the third Lean's kernel decides (`organum/Judge.lean`).

Not proved, and so trusted: the Python around it, which reads files, hashes them, keeps the log in
`.organum/log.jsonl`, runs Lean and Git, and prints; Lean's compiler; and your disk, since you can edit
your own log before you push.

The log is yours. It stays on your machine and out of Git. A push publishes your files and nothing from
the log, unless you pick steps with `--show 3,5` or `--show all`. The one exception: if you retracted a
record you publish, readers are told.
