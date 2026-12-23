# organum: work locally first

A command-line tool for working on Organum entries on your own machine. You enter data, write
claims, check everything, and push once at the end. First version; sending to Organum is
not open yet, so `organum push` only prepares and checks the files.

```
pip install "git+https://github.com/organum-lean/organum-tool"
```

It needs [Lean](https://lean-lang.org/install/), Git and Python 3.11 or later. The first command also
compiles the platform's Lean program, once.

## Try it

```
organum new Ponds --submitter <your GitHub login>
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

## One path for every observation

An observation may come from a program, an instrument, a person or a paper. Each is a table
(`.csv`, `.tsv`, `.json`, `.jsonl`), one row per observation, entered the same way:

```
organum record data/flow.csv --about "Flow readings, one per minute" --from instrument --detail "meter 2, calibrated 2026-11-03"
```

This writes a Lean record with a typed row, the hash of the file, and where it came from. After that
nothing depends on where it came from. If the file changes, `organum check` fails until you run
`organum record` again; if a record is wrong, `organum retract NAME --reason "..."` marks every claim
that rests on it.

## Software that follows its Lean definition

```python
from organum import follows

@follows("mean", data="frogs")
def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0
```

`organum check` runs the function and the definition on the recorded data and on 200 made-up inputs,
small and awkward ones first, and fails with the smallest input it found where they differ. This is a
test, not a proof: a difference that none of the inputs meets is not found. For a number you publish,
state it as a theorem about the recorded data; then the kernel checks the number itself, whatever the
software did.

Types it can make inputs of: `Nat`, `Int`, `Rat`, `Bool`, `String`, lists, arrays, options, pairs,
enumerations and structures of these. Functions with no link are listed, so you see what is not covered.

## The platform is Lean

`Organum/Platform.lean`, an entry in [Organum](https://github.com/organum-lean/Organum), says what a user can
do, when it is allowed, and what it makes public. The program every command asks is compiled from it, at the
commit named in `organum/core/lakefile.toml`. Proved there:

* an action adds one step to the log and changes no earlier one;
* nothing is published without a push, and what is public stays public;
* a push is of exactly the files last checked, and that check passed;
* a published record that its author retracted has its retraction public too;
* a retraction reaches every standing claim that rests on the record.

Not proved, and so trusted: the Python around it, which reads files, hashes them, keeps the log in
`.organum/log.jsonl`, runs Lean and Git, and prints; Lean's compiler; and your disk, since you can edit
your own log before you push.

The log is yours. It stays on your machine and out of Git. A push publishes your files and nothing from
the log, unless you pick steps with `--show 3,5` or `--show all`. The one exception: if you retracted a
record you publish, readers are told.

## In CI

`organum new` writes `.github/workflows/check.yml`, which runs `organum check` on every push.
