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

When you no longer need the example, delete what uses it in `Claims.lean` and `analysis.py`, then run
`organum remove counts`. Do the same for any record you haven't published. Your data file stays where it is.

Commands work from any folder inside the project.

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

If you leave these out, the tool asks. `--from` is `program`, `instrument`, `person` or `paper`. `--detail` says which one, and how. The tool chooses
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

## Plugins

A plugin is a small program, in any language, that you name in `organum.toml`. There are three kinds.

```toml
[read]                                      # read another kind of file
xlsx = "python tools/read_xlsx.py"

[commands]                                  # add a command: organum unused
unused = "python tools/unused.py"

[[follows]]                                 # check software in another language
lean = "mean"
run = "node tools/mean.js"
data = "frogs"
```

**A reader** gets the file's path and prints the table as CSV. This one reads Excel files:

```python
import csv, sys, openpyxl
sheet = openpyxl.load_workbook(sys.argv[1], data_only=True).active
csv.writer(sys.stdout).writerows(sheet.iter_rows(values_only=True))
```

**A program that follows a definition** gets one input per line, as a JSON list of arguments, and prints one JSON
answer per line. A structure is an object with its field names. `data`, `tol` and `cases` mean the same as
for Python; `data` with several arguments is a list of lists. There is no `when` yet.

```js
const lines = require("fs").readFileSync(0, "utf8").trim().split("\n")
for (const line of lines) {
  const [xs] = JSON.parse(line)
  console.log(JSON.stringify(xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length : 0))
}
```

**A command** runs in the project's folder with whatever you type after its name. `ORGANUM_CHECK` is the path
of a file with the last finished check: its claims, the records each rests on, and the software results.

```python
import json, os
last = json.load(open(os.environ["ORGANUM_CHECK"], encoding="utf-8"))
used = {r for c in last["claims"] for r in c["records"]}
print("Records no claim rests on:", [r["name"] for r in last["records"] if r["name"] not in used])
```

To share a plugin, share its file, or publish it as a program people can install and name it the same way. `python`
means the Python the tool runs on. A project's GitHub check needs whatever its plugins need, so install that
in `.github/workflows/check.yml` too. A plugin runs on your machine with your rights, so read one before you use it.

### What a plugin can't do

It hands text to the tool and decides nothing. Lean still checks every proof, the tool still compares every answer, and
Organum's rules still say what may be pushed. A plugin can't replace one of the tool's own commands or file formats,
and it never sees Lean's answers. A record read by a plugin says so in its description, and the check runs the
reader again and fails if the rows differ.

A reader can still read a file wrongly, as a person can type it in wrongly, so look at the record it wrote. And any
program on your machine could edit your files or this tool. That can spoil a check on your
machine, but it can't get a false proof into Organum, which checks every proof again itself.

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
| printed ... it must print one answer for each | The program skipped an input or printed something extra |
| `decide` failed | The claim is false, or too large for Lean to compute |
| cannot make inputs of type ... | Link a definition over plain data instead |
