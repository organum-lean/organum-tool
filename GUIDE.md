# Using organum

Install it, add things, check them, push once at the end. Everything happens on your own machine.

## Install

You need three things first:

1. [Lean](https://lean-lang.org/install/)
2. [Git](https://git-scm.com/downloads)
3. [Python](https://www.python.org/downloads/) 3.11 or later

Then, in a terminal (on Windows, PowerShell):

```
pip install "git+https://github.com/organum-lean/organum-tool"
organum --help
```

To update, run the first line again with `--upgrade --force-reinstall`.

**If your Python is older than 3.11** (`python3 --version` tells you), or you don't want to touch it, use
[uv](https://docs.astral.sh/uv/getting-started/installation/) in place of `pip`. It gets its own copy of Python and
leaves your system's alone:

```
uv tool install --python 3.11 "git+https://github.com/organum-lean/organum-tool"
```

If it then says that its folder is not on your PATH, run `uv tool update-shell` and open a new terminal.
Installed this way, the tool doesn't see the Python packages you have. If your linked software needs some, name
them: add `--with numpy`, for example, once per package. To update, run `uv tool upgrade organum`.

## Start a project

```
organum new Ponds --submitter <your GitHub login>
cd Ponds
organum check
```

The name is one capitalised word. The first run downloads Organum and compiles the platform's program, so it
is slower than later ones.

| File | What it is |
| --- | --- |
| `organum.toml` | the project's settings, with one `[[records]]` entry per data file |
| `data/` | your data files |
| `Ponds/Data/` | the records, written by the tool from `data/`. Never edit these |
| `Ponds/Claims.lean` | your definitions and claims. Add more files beside it as you like |
| `analysis.py` | software that follows a Lean definition |

Delete the example when you no longer need it: its file in `data/`, its `[[records]]` entry, its file in
`Ponds/Data/`, and what uses it in `Claims.lean` and `analysis.py`.

## Add an observation

It may come from a program, an instrument, a person or a paper. The steps are the same. Save it as a table with
one row per observation (`.csv`, `.tsv`, `.json` or `.jsonl`), for example `data/spring.csv`:

```
pond,frogs
north,5
south,9
```

Then enter it, saying what a row is and where it came from:

```
organum record data/spring.csv --about "Frogs heard in spring, one row per visit" --from person --detail "counted by ear"
```

`--from` is `program`, `instrument`, `person` or `paper`. `--detail` says which one, and how. The tool chooses
each column's type, and an empty cell becomes `none`. To choose a type yourself, add a line such as
`types = { pond = "String" }` to the record's entry in `organum.toml`, then run `organum record`. The types are
`Nat`, `Int`, `Rat`, `Bool` and `String`.

**Every row you enter becomes public if you push, and Organum's entries are permanent.** Leave out names and
anything else that should stay private.

## Add a claim

Write it in a Lean file of the project. This is `Ponds/Spring.lean`:

```lean
import Ponds.Claims
import Ponds.Data.Spring

/-! Spring compared with the first counts. -/

namespace Organum.Ponds

/-- the frogs heard at each spring visit. -/
def springFrogs : List Rat := spring.value.map (fun r => (r.frogs : Rat))

/-- more frogs were heard per visit in spring. -/
theorem more_in_spring : mean frogs < mean springFrogs := by decide +kernel

end Organum.Ponds
```

Keep everything in a namespace under `Organum`, as here, and give every definition and theorem a
`/-- description -/`. Organum requires both.

`by decide +kernel` proves a statement that Lean can settle by computing. If the statement is false, Lean
says that `decide` failed. Claims about more than fixed data need an ordinary Lean proof.

## Link your software

Name the Lean definition a Python function should compute:

```python
from organum import follows

@follows("mean", data="frogs")
def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0
```

List the file under `software` in `organum.toml`. `organum check` then runs both on the recorded data and on 200
made-up inputs, and fails with the smallest input it tried where they differ.

| Option | Meaning |
| --- | --- |
| `data` | recorded inputs, as Lean expressions: one, or a list. For several arguments, give a tuple |
| `when` | a function that says which made-up inputs count, for example only probabilities |
| `tol` | how far a number may be from Lean's exact answer. The default is `1e-9` |
| `cases` | how many made-up inputs to try |
| `exact` | `True` to pass fractions instead of floats |

The inputs can be numbers, text, `Bool`, lists, arrays, options, pairs, enumerations, and structures of these.

This is a test, not a proof: a difference that none of the inputs meets is missed. For a number you publish,
state the number itself as a theorem about the recorded data. Then it is right whatever the software did.

## Check

```
organum check
```

```
✓ data      2 records match their files
✓ proofs    2 claims hold
✓ software  analysis.py: mean and mean agree on 1 recorded and 200 made-up inputs

Claims, and the records each rests on:
  Ponds.mean_frogs: counts
  Ponds.more_in_spring: counts, spring
```

Run it as often as you like. A new project also runs it on GitHub at every push, with the version of the tool
that made the project. That version is in `.github/workflows/check.yml`; change it there when you want a newer one.

## Correct a mistake

**The data file was wrong.** Fix it and run `organum record`, with nothing after it. Until you do, `organum check`
fails. Then check again, since a claim may no longer hold.

**You want it on record that the old data was wrong.** Before you enter the fix:

```
organum retract spring --reason "south was 8, not 9"
```

This names every claim that rests on the record. If you never published the record, you don't need this. If you
retract a record and publish it anyway, readers see the retraction.

## Push

Run `organum check` first, then:

```
organum push
```

It copies your files into the form Organum takes, runs Organum's own checks on the copy, and lists what
would be published. **For now it stops there and sends nothing.** You can use it to find out early what Organum would refuse.

It publishes nothing from your log, the private list of what you did here. `organum log` shows that list. To
publish some steps, pick them with `organum push --show 3,5`, or `--show all`.

## Not switched on yet

* Sending to Organum. Contributions are not open yet.
* A store for the original data files. A record holds the rows and the file's hash, so keep the files yourself.
* Keeping where data came from in Organum's own field. Organum takes only `manual` there from a person, so a push
  keeps your `--from` and `--detail` as a comment beside it.
* A web form, for people who don't use a terminal.
* Records over about 90 KB. Split the table into several files.

## Use it in a Lean project you already have

The project must use the same Lean version as Organum and require it in `lakefile.toml`:

```toml
[[require]]
name = "organum"
git = "https://github.com/organum-lean/Organum"
rev = "v0.2.0"
```

Then add an `organum.toml` beside it, naming your Lean libraries and any Python files to compare:

```toml
name = "Ponds"
submitter = "<your GitHub login>"
lean = ["Ponds", "Results"]
software = ["analysis.py"]
```

Add `.organum/` to `.gitignore`. Records you already wrote in Lean are found without any `[[records]]` entry.

## When something fails

| It says | Do this |
| --- | --- |
| `lake` not found | Install Lean, then open a new terminal |
| `organum` is not recognised | Run `python -m pip install ...` as above, and check that Python's scripts folder is on your PATH |
| could not be loaded: No module named ... | Install that package where the tool is: with `pip`, or `--with` if you used uv |
| no organum.toml here | Go to the project's folder |
| put every declaration in the namespace ... | Wrap the file's contents in `namespace Organum.Ponds` ... `end Organum.Ponds` |
| changed since it was recorded | Run `organum record` |
| not saved as UTF-8 | In Excel: Save as, CSV UTF-8 |
| `decide` failed | The claim is false, or too large for Lean to compute |
| cannot make inputs of type ... | Link a definition over plain data instead |
