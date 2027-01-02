# Using organum

The usual way is short: [start a project](#start-a-project), open it with your AI, write what you want, [check the page it shows you](#ask-for-something-and-check-the-answers), and get an answer. The [README](README.md) shows it.
The rest of this guide is for when you need it. Everything happens on your own computer until you publish.

Your AI types most of these commands for you. Each is a verb, and then a thing: a file, a name in your project, or somebody else's work as `owner/project`.

| You want to | You type |
| --- | --- |
| start, or try somebody's published project | `organum new NAME`, `organum open OWNER/PROJECT` |
| enter data after you saw it | `organum record WHAT` |
| say what you want, say that the Lean asks for it, and check an answer | `organum ask "WISH"`, `organum certify NAME`, `organum answer NAME FILE` |
| see what is known, and what one statement rests on | `organum find WORDS`, `organum show NAME` |
| check everything again | `organum check` |
| share your work, and build on somebody else's | `organum publish`, `organum use OWNER/PROJECT` |
| take a record of yours back | `organum withdraw NAME` |
| rarely: change your name, key or AI; save a paper's claim before its test | `organum set`, `organum freeze CLAIM` |

An option means the same everywhere: `--ai NAME` says that this AI did it, `--no-ai` leaves out work that carries the AI tag, and `--unseen` says that nobody looked.

## Install

One line installs the tool and what it needs, without an administrator. It leaves alone what you already have.

On Windows, in PowerShell:

```
powershell -ExecutionPolicy ByPass -c "irm https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.ps1 | iex"
```

On macOS and Linux:

```
curl -LsSf https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.sh | sh
```

Lean itself is a download of about 690 MB, and the installer tries it once before it goes on. On Windows, Smart App Control can keep Lean from
starting. The installer then says so and stops, and so does the tool. Leave that protection on, and use another computer for now.

Then open a new terminal and run `organum --help`. To update, run the same line again.

**By hand.** You need [Lean](https://lean-lang.org/install/), [Git](https://git-scm.com/downloads) and [Python](https://www.python.org/downloads/) 3.11 or later. Then:

```
pip install "git+https://github.com/organum-lean/organum-tool"
```

To update, add `--upgrade --force-reinstall`.

**If your Python is older than 3.11** (`python3 --version` tells you), or you don't want to touch it, do what the one line does and use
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
organum new Ponds
cd Ponds
```

The project's name is one capitalised word. The first time, the tool asks for your name, which people read beside your work, and makes you a
key, whose fingerprint is your **tag**: every record you enter carries it ([why](#choose-whose-records-count)). The first run downloads Organum and compiles the platform's program, so it
is slower than later ones. If you have Claude Code, it offers to add Organum to it. Then type `claude` and write what you want, or look around yourself with `organum check`.

| File | What it is |
| --- | --- |
| `organum.toml` | the project's settings, with one `[[records]]` entry per data file |
| `data/` | your data files |
| `Ponds/Data/` | the records, written by the tool from `data/`. Never edit these |
| `Ponds/Claims.lean` | your definitions and claims. Add more files beside it as you like |
| `analysis.py` | software that follows a Lean definition |
| `AGENTS.md` | what an AI that works here reads first: a new wish becomes a challenge before it starts. Change it as you like |

When you no longer need the example, run `organum withdraw --example`. It takes out the frogs and leaves everything you wrote yourself.
`organum publish` asks for this, so that the example never travels with your work. To take out a record of your own that you haven't published,
delete what uses it, then run `organum withdraw NAME`. Your data file stays where it is.

Commands work from any folder inside the project.

## The words used here

They mean the same in the paper, in Organum and in the tool.

| Word | Meaning |
| --- | --- |
| record | an observation, with where it came from |
| claim | a statement with a proof that Lean accepts |
| certificate | the records and axioms a claim rests on. `organum check` lists the records, and fails on any axiom beyond Lean's three |
| challenge | what somebody asks for, stated in Lean about records |
| certified | the person who asks has read the Lean and says that it asks for what they want |
| answer | something given for a challenge, with a proof that it meets it |
| accepted | Lean's kernel checked that proof against the certified challenge |
| marked as wrong, or retracted | somebody said that the record is wrong, and why. Nothing is deleted |
| entry | anything that goes into Organum: a definition, a record, a claim |

## Start from your claims

For a paper, write what it will claim before you have results. That tells you which tests to run and what each
result would mean. Work down from the main claim to something simpler you can test, then to the tests:

```toml
[[claims]]
name = "Follows"                 # a definition in your Lean files
role = "main"

[[claims]]
name = "WetHelps"
supports = "Follows"             # the claim above it
because = "ponds near us stand for ponds in general"
leaves_out = "other seasons"
sample = "Fair"                  # what the sample must look like, also a definition
test = "two visits to each pond, one wet and one dry"

[[claims]]
name = "toads"
role = "future"
words = "Toads would follow the rain too."
```

In Lean, a claim is a definition that takes the results, so you can write it before they exist. Two made-up results
show that the test can go either way:

```lean
/-- more frogs are heard on wet days. -/
def WetHelps (l : List Visit) : Prop := heard (l.filter (fun v => !v.wet)) < heard (l.filter (·.wet))
instance (l : List Visit) : Decidable (WetHelps l) := by unfold WetHelps; infer_instance

/-- it can hold. -/
theorem can_hold : WetHelps [⟨"n", true, 2⟩, ⟨"n", false, 1⟩] := by decide +kernel
/-- it can fail. -/
theorem can_fail : ¬ WetHelps [⟨"n", true, 1⟩, ⟨"n", false, 1⟩] := by decide +kernel
```

| Field | Meaning |
| --- | --- |
| `role` | `main`, `part` (the default), `side` for a claim beside the main one, or `future` for what you don't support here |
| `supports` | the claim it carries |
| `because` | why it carries that claim, where Lean doesn't prove it |
| `leaves_out` | what this simpler claim drops |
| `test` | how the results will be got. Needed before you freeze |
| `sample` | a Lean definition the results must also meet, so that a bad sample isn't read as a failed claim |
| `reports = true` | it only reports a level. Any result would satisfy it, so it can't fail |
| `words` | what Lean can't state. It is shown as argued, not checked |

A claim that takes no results holds in general: a proof settles it, and it needs no test.

`organum show claims` shows them as a tree. The tool reads from Lean what each entry can't settle by itself: whether a claim
can fail, what answers it, and which steps up are proved. A step counts as proved when a theorem concludes the
upper claim from the lower one, and anything else that theorem needs is shown as an assumption.

**Edit freely until the test runs. Then freeze it:**

```
organum freeze WetHelps --results unseen
```

This saves the claim and everything it is defined from in `claims/WetHelps.v1.json`. Commit and push that file before
the test runs: until then, only your machine says when it was frozen. If the results are already known, say
`--results seen`, and point to where the rules were fixed with `--note`.

After that, `organum check` fails if the claim changes. To change it, freeze it again with `--note "why"`. The old
version stays, and the page shows both.

**To answer it,** enter the results and prove the claim, or its negation, about them. A record can take the
row type you wrote before the data: add `--shape Visit`, and each column goes to the field of the same name.

```lean
/-- more frogs were heard on wet days. -/
theorem wet : WetHelps visits.value := by decide +kernel
/-- the sample was balanced. -/
theorem fair : Fair visits.value := by decide +kernel
```

The tool can't know whether someone had seen the results. It takes your word, except where an answer already exists.

## Add an observation

An observation may come from a program, an instrument, a person or a paper. However it comes in, the same things happen:

1. The tool brings it into the project's `data/` folder as a table, one row per observation, and **keeps the original** byte for byte.
2. **You see it**: every row, where it came from, and the type of each column. Nothing is entered yet.
3. You type `yes`, and it is a record. Or `no`, correct the table, and `organum record NAME`.

| What you have | What you type |
| --- | --- |
| a file (`.csv`, `.tsv`, `.json`, `.jsonl`), anywhere on your computer | `organum record ~/Downloads/spring.csv` |
| an address of a public source | `organum record https://...` |
| numbers in a notebook or in your head | `organum record --typed` |
| a paper or a picture, and an AI you connected | `organum record smith2020.pdf --ask "each pond's mean number of frogs, from table 2"` |

It asks what one row is, what it came from, and which one and how. You can also say it at once:

```
organum record spring.csv --about "Frogs heard in spring, one row per visit" --from person --detail "counted by ear"
```

`--from` is `program`, `instrument`, `person` or `paper`. An empty cell becomes `none`. The tool chooses each column's type and shows it. To choose
yourself, answer `frogs=Rat` instead of `yes`, or give `--type frogs=Rat`. The types are `Nat`, `Int`, `Rat`, `Bool` and `String`.

**The record says how it came in.** If it was fetched, from where and on which day. If an AI read it, which AI. If nobody looked (`--unseen`,
for scripts), that nobody did. What it can't say is listed under "Not known": which paper, whether an AI read it, where in the original
a row stands, or how a program was run. The tool can't tell that an AI read something if nobody says so. The table can change later: `organum record` alone shows you what it is now and enters it again. What was fetched, and
the original of what an AI read, can't change without the check failing.

**The tool checks every record before it is entered,** and nothing skips that, `--unseen` included. It looks for:

* rows with more or fewer cells than the header, also in a CSV or TSV file that a program of yours read (`--inputs`, `--originals`);
* columns that mix numbers and text, columns without a name, and letters that were lost;
* identifiers that are missing or stand there twice. It takes a first column called `id` as one. Name others with `--id patient,visit`, or say `--id none`;
* another number of rows than the original has, if that is a table;
* numbers that an AI wrote and that aren't in the original, if that is text.

If it finds something, correct the file and run `organum record NAME` again. If the data is right as it is, say why: `organum record NAME --despite "the site stopped
weighing"`. The record then tells its readers what was found and your reason. It also says what the tool checked and what it couldn't. This runs on your own computer, so
it finds mistakes, and is no proof against somebody who changes the tool. A record that was entered before the tool did this stays as it is, and `organum check` names it.

**If the source gives something that isn't a flat table,** such as JSON with lists inside, keep it as the original and name a program that makes the
table (`--made-by`, below), or have your AI read it with `--ask`.

### Connect your AI

No AI is needed, and none is built in. If you want one to write challenges, try answers, read papers and pictures, or explain Lean to you, connect any AI in one of two ways:

```
organum set ai mine --command "PROGRAM" --model "which AI it is"
organum set ai mine --address https://.../chat/completions --model MODEL --key MY_AI_KEY
organum set ai mine --try
```

* **A command** on your computer. It gets the question on standard input and prints the answer. It runs in an empty folder that holds only the file
  to read, so it doesn't see your project. This is how you use a model on your own machine, or a program of your own.
* **An address** that speaks the common chat format, which most providers and local servers offer. Text, pictures and PDFs are sent as they are; whether
  the model can read them depends on the provider.

**Your key stays yours.** `--key` is the *name* of an environment variable that holds it. The key is never written in the project, the log or the
settings, and never shown in an error. The connection is kept in `~/.organum/ai.toml`, for you alone. A project can't choose an AI, so opening
somebody else's project sends nothing anywhere. With `--ask`, the file goes to the AI you chose, and the tool says so.

**An AI can misread.** It is asked to copy, never to calculate, and to say in a column `found_in` where each row stands. You see the rows beside that before they
are entered, and the record names the AI that answered.

**A subscription is not a key.** Providers have rules for using a plan you pay for from another program, and they change. Check your provider's before
you connect a command that signs in with one. If your plan includes an assistant of its own, let that assistant use Organum
instead, as with [Claude Code](#use-it-with-claude-code): it reads the paper, and hands over the table with `--originals smith2020.pdf --ai "its name"`.

### What a program gives

Some work is too slow for Lean or needs another language. Run it with the tool, and what it prints becomes a record, with everything somebody else needs to run it again:

```
organum record --run "python dice.py seed.txt" --name dice --about "a thousand rounds with two dice"
organum record --run "./dice 1000" --with "C, gcc 14.2.0" --code dice.c --name dice --about "a thousand rounds with two dice"
organum record dice --again
```

The program prints a table as CSV. The record keeps the command, the language and its version, a fingerprint of the program, of each file it read and of what it gave, who ran it, and when. Files that
the command names are found by themselves; name others with `--inputs`. For Python the version is found too.

**The tool can't see what a program reads.** So each such record says that it isn't known whether the program read files that nobody named. If
the program's text speaks of files in your project that aren't named, the tool shows which. If the files came from another program,
record that run too.

**Lean doesn't check what the program did.** What you prove from the record is true of what the program gave, and the check, the page and `organum find` say so wherever something rests on such a run. `--again` runs it once more
and says whether it still gives the same. The ordinary check doesn't run it, but it refuses a table that isn't the one the run gave.

**It ran before you had this tool?** Enter its output, and say what you know. `--with`, `--code`, `--inputs` and `--ran-on` are optional, and what you leave out is written down as unknown:

```
organum record old.csv --ran "python dice.py" --ran-on 2024-05-03 --name old_dice --about "a thousand rounds with two dice"
organum record found.csv --ran unknown --with Python --name found --about "a table that a colleague left behind"
```

Nothing is refused because it is unknown. Readers see exactly what isn't known.

**Made from something that is here already?** Then a correction reaches it too. When a program reads the file of a record, the tool makes the link itself. Otherwise name the record or the result:

```
organum record half.csv --about "half of each count" --from person --detail "by hand" --made-from counts
```

What rests on `half` then rests on `counts` as well, through any number of such steps. If `counts` is marked as wrong, nothing that rests on `half` stands. The same table entered by somebody else, without that link, isn't touched.

### Tables made by a program, and comparing with the source

**If a program made the table from other files,** such as saved replies, keep those files and name the program:

```
organum record data/replies.csv --about "One reply" --from program --originals "data/originals/*.json" --made-by "python tools/read_replies.py"
```

The program gets the files' paths, one per line, and prints the table as CSV. The tool writes the table, and every
check makes it again and compares. If no program made it, name the files with `--originals` alone. The record then
holds their fingerprint, but nothing compares them with the table. Keep originals under `data/`, where Git leaves
their bytes alone.

**Say that you compared it with its source.** Lean can't know whether a record says what its source says. If you
looked, or checked a sample, keep that:

```
organum record spring --compared --source "my notebook, May 3" --rows all
```

The tool asks you to confirm, and keeps it in `compared/`. The check and the page then show who compared what. An AI
gives its name with `--ai NAME`. When the record changes, the new version counts as not compared yet. This is
optional: a record nobody compared works just the same, and the page says so.

**Every row you enter becomes public if you publish, and others may have copied it before it can be removed.** Leave out names and
anything else that should stay private. The originals aren't in the published file (a table of your own is, so that it can be checked), but they are part of your project's folder. If you put that folder in
a public repository, leave out papers you may not share (`.gitignore`); others then can't check those records against their originals.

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

`by decide +kernel` proves a statement that Lean can settle by computing. If the statement is false, the tool
says so, with the value Lean gets.

**Take figures from records, not from memory.** If a claim has figures or text typed in and names no record, the check
lists it. That's fine for mathematics and made-up examples. A figure you measured or read somewhere belongs in a
record, or nobody can see where it came from. It doesn't list a figure written straight into a claim that also names a record.
The check also names every definition of yours that a claim uses and that has figures or text written into it. A limit you chose is fine there. Data isn't: it belongs in a record, or nobody sees where it came from.
The tool finds what is typed, but it can't know which figures are yours to choose and which describe the world. That is for you to say, and for whoever certifies.

Claims about more than fixed data need an ordinary Lean proof.

## Ask for something, and check the answers

Say what you want in your own words, and let [your AI](#connect-your-ai) put it into Lean:

```
organum ask "a pond where at least 4 frogs were heard at every visit"
```

You see the words, the Lean, and what the AI decided that you didn't say. It is a draft in `Ponds/Asked/`: change it, delete it, or certify it. The AI gets your
wish and your project's Lean, without the rows of your data. You can also write it yourself, or have Claude Code do it.

Keep a challenge small: one wish each. Before you certify it, ask three things. Does it accept something wrong? Does it refuse something right? Can it be carried out at all? What Lean can't check should stand above it in plain words, as what has to be trusted. In Claude Code, a second Claude looks for such faults once before you see the challenge. If others are going to answer it, say so, and the check is more thorough.

A **challenge** says exactly what you want, in Lean, with plain words above it. It names the records it is about:

```lean
/-- Name a pond where at least 4 frogs were heard at every visit. -/
def LivelyPond (pond : String) : Prop :=
  let visits := counts.value.filter (·.pond == pond)
  visits ≠ [] ∧ ∀ v ∈ visits, 4 ≤ v.frogs
```

**Certify it.** Lean can't know what you meant, so you say that the Lean asks for what the words say:

```
organum certify LivelyPond
```

The tool shows the Lean, every word of yours it is made of, the records, and the figures typed into it. Below that stands the page to check: the words, and in a few lines what to watch out for. Then it asks you. A limit you chose, such as the 4 above, is fine
there. A figure that was measured or read somewhere belongs in a record: typed into a challenge, it would never show on the certificate.

**To rule out figures without a record,** enter the data first, look at it, and write a challenge that names those records and leaves nothing to
choose. Then every accepted answer is about those records, whatever else is typed into its proof. A challenge that asks for something to exist,
or has a blank to fill, lets the answer bring figures of its own. `organum answer` and `organum check` show them, and can't refuse them.

It keeps your
answer in `challenges/LivelyPond.json`. Commit that file with the challenge. If the words or the Lean change later,
`organum check` fails until you certify it again. That also holds for a word of Organum's own library that it uses, if your project moves to another version of Organum. Correcting a record doesn't undo it, since what you ask for stays the same;
the check says that the data was corrected.

**If you don't read Lean,** let an AI put it in plain words first. [Connect yours](#connect-your-ai) once, then:

```
organum certify LivelyPond --explain
```

It says what an answer must deliver and what the Lean leaves open. It gets the Lean without your words above it, so it can't just repeat what you hoped for. It can be wrong, so the text is marked as an
AI's, the Lean stays beside it, and `challenges/LivelyPond.json` keeps which AI explained it and what it said. Readers see that too, also in what you publish, because your yes rests on it. In Claude Code you can simply ask Claude. To use a program of your own instead, name it in `organum.toml`.
It reads the question and prints the explanation:

```toml
[explain]
run = "python tools/explain.py"
```

**Anyone can answer it,** a person or an AI, with a small Lean file:

```lean
theorem answer : LivelyPond "north" := by unfold LivelyPond; decide +kernel
```

```
organum answer LivelyPond north.lean
```

```
✓ accepted: LivelyPond "north"
  rests on: counts
  kept as Ponds/Answers/North.lean
  to build on it: `import Ponds.Answers.North`, then `Answers.North.answer`
```

The file is compiled apart from your project. Then Lean's kernel says whether it proves the challenge as you certified
it. An answer that is accepted becomes part of the project, and later work can use it. A refused one leaves
nothing behind.

**A result that nobody asked for** needs no challenge. `organum prove warm.lean` keeps any theorem that Lean accepts, for example a step that later answers use:

```lean
/-- Every visit saw at least one frog. -/
theorem warm : ∀ r ∈ counts.value, 0 < r.frogs := by decide +kernel
```

It is "proved from its records", and not "accepted", because nobody certified that this Lean says what somebody meant.

**When a correction ends an answer,** it doesn't stand in the way of others. What doesn't rest on the corrected record can still be handed in. A new answer to the same challenge takes the old one's place, and the old one moves
to the folder `fallen/`, together with whatever was built on it. Until then `organum check` says what no longer holds.

**Let your AI try:** `organum answer LivelyPond`, without a file. It gets the challenge and your project with its data, has three tries, and sees why each was refused. What
is accepted carries the AI's name. Every try, with the reason it was refused, stays in the folder `ai/`, so that others can see the work. Delete it if you don't want to share it.

**It can say that data is missing.** Then it says in plain words what it needs, and nothing is made up. You enter that data and run the same command again. If your project has a program that can get such data, name it in `organum.toml`:

```toml
[needs]
papers = { run = "python tools/papers.py", about = "one paper", asks = "a topic, in a few words" }
```

The AI is told what each program must be given (`asks`), and may ask for one. You see the exact command and say whether it runs. What it prints becomes a record of a program's run, once you have looked at it, and the
AI tries again with it. In a terminal this goes on by itself; elsewhere the tool prints the command to type. Every request stays in `ai/`, with the tries.

**A score is not a proof about new cases.** Some challenges can only be measured, such as "make at most 80 mistakes on 50
new requests". Then the results are a record, and the challenge takes them as an input. An answer proves the score *on that record*:

```lean
theorem answer : Understands 80 tries.value := by unfold Understands; decide +kernel
```

The tool calls it **measured**, here, in the check and on the page. It is true of what was recorded, and it says
nothing certain about other cases. Say in the record's description which method was tried, with its version, and how the
cases were chosen. Lean can't check those. An answer whose data is typed in is marked as resting on no record.

**Lean doesn't know what words mean.** An answer can bring text of its own, such as a policy whose sentences carry labels: "without severance, except where the law
requires it" can be labelled as no severance, and Lean accepts it. The tool then says that you have to read the text. To rule it out, put the exact sentences you want in the challenge, and ask that anything else is named as an addition.

**Only a person certifies.** The command wants somebody typing in a terminal. An AI that certifies gives its name with
`--ai NAME`, and the check, the page and every answer then say that no person did. The tool can't tell when
an AI pretends to be you.

**More than one can certify the same challenge.** If somebody else certifies it, or an AI does beside you, both are kept, and the challenge counts as certified while at least one of them stands.

What somebody says counts only if they said it themselves, so whoever isn't the maker of the project signs their certification. They take your project in with `organum use`, then type the same command:

```
organum certify Ponds_4b27f05936c84d1ea2f09b8c5d317e60.LivelyPond
```

They see the words, the Lean and whose records count, and sign with their own key. That is kept in their `signatures/`, and is published with their project. If they send you the file, you can put it beside your own certification:

```
organum certify LivelyPond --signed certified-by-ben.json
```

**You certified it and it was a mistake?** Take that back. It stays, marked as wrong, and what it certified is no longer accepted unless somebody else's certification stands:

```
organum withdraw LivelyPond --wrong "it says at every visit, and I meant most of them"
```

The answers stay proved, since Lean's proof doesn't depend on who certified the words. Only the person who gave a certification can end it. An AI takes back its own with `--ai NAME`.

**If you certified it before,** for example by locking a commit, keep the real day:

```
organum certify LivelyPond --earlier 2026-12-25 --evidence "commit 1a2b3c4"
```

It then shows both days: when it was certified, and when it was entered here. Add `--by NAME` if somebody else did. That is only your word for it, and readers see so: to count, they must sign it themselves, as above.

**Files from people you don't trust.** On Linux with [bubblewrap](https://github.com/containers/bubblewrap) installed
(`sudo apt install bubblewrap`), the file is compiled in a sealed-off space, without network and unable to write
anywhere else. Windows and macOS have no such thing here, and the tool says so each time. The proof is checked just the
same, so for your own files it makes no difference.

## Choose whose records count

Nobody decides for everybody which records can be trusted. Every record carries the **tag** of who entered it, such as `4b27f05936c84d1ea2f09b8c5d317e60`, and
you say in your challenge whose records an answer may rest on. Put a list beside the challenge, with its name and `_people`:

```lean
/-- the people of our lab. -/
def lab : List String := ["4b27f05936c84d1ea2f09b8c5d317e60", "7d31a462958f4c0b9e6a1f83c2d5b074"]

/-- whose records may show it. -/
def LivelyPond_people : List String := lab
```

A **group** is a list like `lab`, which several challenges can use. You can join lists with `++`. To allow only certain public sources, whoever fetched from them,
add `LivelyPond_sources : List String := ["clinicaltrials.gov"]`. With both, a record must pass both. With neither, anybody's records count.

Before you certify, you see whose records count, and each record in your project, and in the work of others that it uses, that an answer could rest on today, with who entered it and where it came from. Without a limit you
are warned, because somebody could enter a made-up record that gives the answer they want:

```
Whose records count:
  It may rest on anybody's records, from any source.
  ! There is no limit. Somebody could enter a made-up record that gives the answer they want, and only the certificate would show it.
    To count only your own records, write beside it:  def LivelyPond_people : List String := ["4b27f05936c84d1ea2f09b8c5d317e60"]
  Records in this project, or in work that it uses, that an answer can rest on today:
    counts: entered by you (4b27f05936c84d1ea2f09b8c5d317e60). Source: person: counted by ear
```

A source is what the person who entered the record says. Only the tag is checked, for work that somebody published.

**You can also ask that somebody compared the data with its source.** Then an answer may rest only on records that one of these people [compared](#tables-made-by-a-program-and-comparing-with-the-source), and the
check shows who, with what and on which day. A comparison by an AI doesn't count for this:

```lean
/-- who must have compared the records with their source. -/
def LivelyPond_compared_by : List String := ["4b27f05936c84d1ea2f09b8c5d317e60"]
```

**Work made with an AI carries a tag, and that is all.** `organum answer NAME file.lean --ai "the AI's name"` keeps it with the answer, a record that
an AI read names it, and `organum publish` asks whether one helped. Nothing is refused for it. Whoever would rather do without:

* `organum find --no-ai` leaves such work out.
* `def LivelyPond_no_ai : Bool := true` beside a challenge refuses answers with the tag, and answers that rest on work with it.

A missing tag is only the author's word: nobody can see from a proof who wrote it.

**Definitions, claims and challenges carry both tags too:** who wrote them, and which AI helped. You see them before you certify, so you know whose
definitions a challenge uses, and `organum show NAME` and `organum find` show them as well.

```
Who wrote these definitions:
  Lively, frogs: Thomas (4b27f05936c84d1ea2f09b8c5d317e60), written with Claude Opus 5.6
  mean: Ann Lee (7d31a462958f4c0b9e6a1f83c2d5b074), in Ponds
```

* **Who wrote it** is the tag of the project, and for work that somebody published, the tag whose key signed it. In a copy made with `organum open`, it says whose project it was.
* **Which AI helped** is what the author says. `organum ask` and `organum answer --ai` write it down. In a file you or your AI wrote, end the words above a definition with
  `Written with NAME.`, or put `/-! Written with NAME. -/` under the imports if it wrote the whole file.

What holds for these lists and this switch:

* They are part of what you certify: you are shown them, and if one changes, you certify again. So nobody can pick the people after seeing which ones give the answer they like.
* An answer that rests on any other record is refused, also when the record is used deep inside somebody else's proof. The refusal names the record and its tag.
* An AI that needs somebody else's records asks you. If you agree, it adds the tag, and you certify the challenge again.

```
✗ refused: it rests on trials, entered by 7d31a462958f4c0b9e6a1f83c2d5b074 (Ben), whose records the challenge doesn't allow
```

**A tag is not a name.** It is a fingerprint of a key that the tool makes on your computer the first time you start a project, so no two people have the same one and nobody gives it out. It says nothing about you: your name
and your accounts are not in your records, so they can change, and nobody else can take over your tag by taking your old name. `organum show me` shows yours. Give it to people who want to use your
records. A lab or a company can have a tag of its own: `organum new Ponds --submitter TAG --called "Our lab"`.
To see names beside other people's tags, list them in `organum.toml`. They are only for reading:

```toml
[people]
"7d31a462958f4c0b9e6a1f83c2d5b074" = "Ben"
```

**What a tag proves.** For a record in your own project, the tag is you. For one in Organum, Organum's check confirms who sent it. For one that somebody published, its maker's signature shows it, and your computer checks that. `organum use` also shows you the GitHub account it came from, and refuses the same tag with another key later, unless its maker announced the change. A record from anywhere else has
no confirmed tag, whatever it says, so a challenge with a list refuses it. A tag says who entered a record, not whether it is true.
A public source counts only if this tool or Organum fetched the record from there. For records in Organum's own library, limit the people instead: the source is only a comment there.

### Keep your key safe

Your key is a file on your computer, and `organum show me` says where. With it you sign what you publish, so whoever has the file can sign as you. Never put it in a project or send it to anybody.

Beside it is a **spare key**. Move that file somewhere else before you publish, such as to a USB stick: if you lose your computer, it is the only way to keep your tag.

| What happened | What you type |
| --- | --- |
| you have a second computer | copy the key file there, then `organum set key FILE` |
| your computer is gone | `organum set key SPARE-FILE --replace` |
| somebody may have copied your key | `organum set key SPARE-FILE --replace --since 2026-12-25`, the day from which it no longer counts |

You get a new key and a new spare key, announced by the one you gave. Your tag stays the same, and what you signed before still counts. Others hear of the new key when they next
get something of yours, so publish again soon. If a thief announces a key of their own first, somebody who saw only that one will refuse yours. Then only people can sort it out, so say publicly which one is yours.

## Put an answer to use

An answer can be something that does a job for you, not only a value. The challenge says what it must do, so any method will do,
as long as it comes with a proof. This one asks about whatever people missed before:

```lean
/-- somebody says that an accepted answer wasn't what they wanted. -/
structure Report where
  challenge : String
  missing : String

/-- Whatever was missing in at least two reports is asked about, and nothing else is. -/
def AsksAgain (ask : List Report → List String) : Prop :=
  ∀ reports m, m ∈ ask reports ↔ 2 ≤ (reports.map (·.missing)).count m
```

Certify it. Then an answer is a function with its proof, accepted by `organum answer AsksAgain ask.lean`:

```lean
/-- whatever was missing twice. -/
def ask (reports : List Report) : List String :=
  let missing := reports.map (·.missing)
  missing.eraseDups.filter (2 ≤ missing.count ·)

/-- it asks what it should. -/
theorem answer : AsksAgain ask := by
  intro reports m
  simp only [ask, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
  exact ⟨(·.2), fun h => ⟨List.count_pos_iff.mp (by omega), h⟩⟩
```

The reports themselves are an ordinary record: `organum record data/reports.csv --shape Report`. Say in `organum.toml` when the
answer runs, and on which data:

```toml
[before]
certify = "ask reports.value"          # or a list of these
```

From then on, `organum certify` shows what it says, after the words and the Lean and before the question:

```
Before you answer:
  ask: visits in the rain
```

To use another method, get another answer accepted and name it here instead. For now, `certify` is the only moment, and
the answer must give a list of texts.

**Somebody else's method** arrives like any other work: `organum use OWNER/PROJECT`, then name it here in full, such as
`"Ponds_7d31a462958f4c0b9e6a1f83c2d5b074.ask reports.value"`. If its author published the proof with it, that is enough, and the check names whose
challenge it meets. Or certify a challenge of your own and prove that the method meets it. A method can only calculate:

- What you took in is a definition that Lean's kernel checked. Your computer makes the program from it, so no program of the author arrives.
- It isn't run if anything it uses can reach outside Lean (files, the network, other programs), or runs other code than its definition says.
- It is stopped after 30 seconds, or when it takes more than 2 GB of memory. On Linux with `bubblewrap` it also has no network and can't write anything.
- Its answer is text, shown to you on single lines. It can still be wrong or misleading where the challenge leaves room.

**It can't weaken a check.** It runs only while a theorem says that it meets a challenge that is still certified as it
stands. What it says is text for you to read, and it never counts as a yes or as a proof. One that can't run is named, and
certifying goes on without it. `organum check` lists what runs, and what it was proved to do.

The proof covers what the challenge says and no more. If the challenge doesn't ask for useful questions, the
questions may be useless.

**A program that asks an AI can't be put to use here,** since nothing proves what it will do. It can have a measured score, as above. You can run it as a
[command](#plug-ins), and its results count for nothing until Lean has checked them.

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

## Tie your paper to its claims

Name the paper's files and a list of its sentences:

```toml
[paper]
text = ["paper/**/*.tex"]
sentences = "paper/sentences.txt"
```

In the list, each line is a piece of the paper's own text, with every proved number replaced by its theorem:

```
We heard {total} frogs
[wet, fair] more on wet days
```

`{total}` is the number the theorem `total` states, such as the 14 in `heard visits.value = 14`. `{counts.2}` is the second number of
a list, and `{|change|}` leaves out a minus sign. `[wet, fair]` ties a sentence to claims without a number. A line
starting with `! ` is a difference you know about. `organum check` fails if the paper says anything else.

A sentence you don't list isn't checked. Nor does the tool check that a sentence in brackets means what its claims say.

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

## Read the page

`organum show page` turns the last check into one page, `.organum/page.html`. It shows each claim in plain words, how it was
tested, what it rests on, and the words it defines for itself. Read those closely: a proof can be right about
a word that doesn't mean what you think.

Names on it look like `yourlogin/ponds/mean_frogs`: the person, the project, the claim. This form may still change.

## Draw an answer

`organum show --answer FILE` draws an answer written in Markdown as one page, `.organum/answer.html`, and opens it. Where a sentence says what a statement says, link it: `[the sentence](organum:NAME)`.
Each linked sentence opens onto its range, what it assumes, and the records it rests on, with where they came from. If the files changed since the last check, the project is checked first. Without `FILE` it draws the last answer again, as things stand now.
The page decides nothing: what holds, and in which words, is what `organum show` says.

Other programs can draw the same. `organum show --pane` reads the answer from standard input and gives all of that as JSON, `organum show NAME --card` gives a small piece of HTML for a chat, and `--in FOLDER` names the project if you aren't in it.

## What may be said of a result

There are two verdicts, and they say different things:

* **Proved from its records.** Lean's kernel accepted the proof, and every record behind it is named and stands. Nobody has to certify anything for this. It says nothing about whether the words above the statement say the same as its Lean.
* **Accepted.** It is that, and it is exactly what somebody certified, within the limits they set.

`organum show NAME --verdict` prints the verdict as JSON, for other programs, with everything a reader needs to judge it: the exact statement and its definitions, who wrote, certified and answered
the challenge, each record with who entered it, how it came in, what isn't known of it and what it was made from, the objections and notices, the figures and texts that were typed in, the version of Lean, and the day somebody last looked for corrections.
What the statement itself uses stands under `relies_on`: whoever uses the result relies on that. The records under `proof_only` are only used on the way to the proof.

If a version of Lean turns out to be faulty, what was checked only with it isn't proved. Name such versions in `checks.toml` (see [whose check counts](#whose-check-counts-for-you)). Nobody publishes a list of them yet.

## Correct a mistake

**The data file was wrong.** Fix it and run `organum record`, with nothing after it. Until you do, `organum check`
fails. Then check again. Lean goes through every claim that rests on the record, and the check says which still hold, which
are false now, and which need a new proof:

```
✗ counts was corrected. Of the 4 claims resting on it:
  ✓ 2 still hold: Ponds.visits, Ponds.Answers.North.answer
        in words: four visits.
        in words: a pond where at least 4 frogs were heard at every visit.
  ✗ 1 is false now:
    Ponds.mean_frogs (Ponds/Claims.lean, line 14) says:
        in words: five frogs were heard per visit on average.
        mean frogs = 5
      but
        mean frogs is 21/4
  ? 1 needs a new proof:
    Ponds.not_four (Ponds/Claims.lean, line 22). It is true when run. It was proved from something that no longer holds
```

The sentence after "in words" is the one its author wrote above the claim. Nothing checks that it says the same as the Lean.
Change what a false claim says, or take it out. "False" and "true when run" come from running the statement, and
Lean checks the new proof as always. When Lean can't run a statement, the claim is listed as needing a new proof.

**You want it on record that the old data was wrong.** Before you enter the fix:

```
organum withdraw spring --wrong "south was 8, not 9"
```

This names every claim that rests on the record, and keeps the retraction in `retractions/`. Commit that file, and
whoever reads the project sees what was wrong and why, also after you enter the fix. No answer to a challenge is
accepted while it rests on it. If you published the record, publish again, and whoever uses it is told.

**Somebody else's record or certification is wrong.** Say so in the same way, with its name. What you say is an objection. You sign it with your key, readers see it beside what it is about, and it ends nothing: only its maker's own mark does.

```
organum withdraw Ponds_4b27f05936c84d1ea2f09b8c5d317e60.frogs --wrong "two ponds were mixed up"
```

**A definition is faulty, or a condition doesn't hold.** Say so in the same way, with the name of the definition or of the proved statement, yours or somebody else's:

```
organum withdraw Ponds_4b27f05936c84d1ea2f09b8c5d317e60.warmest --wrong "it leaves out visits without a count"
```

For a challenge that is certified, this speaks of its certification. For any other definition or statement it is a notice: readers see it with every result whose statement uses that definition, directly or through another, and it ends nothing. Whoever reads it decides.

What you sign is kept in `signatures/`. Send that file to the maker, who can put it in their own project, or publish it with yours. A mark can't be taken back, and neither can a notice or a signed certification: if one was a mistake, mark it as wrong.

If nobody else has seen the record, you don't need this: just enter the fix.

## Publish, so that others can use your work

```
organum publish
```

You publish in a repository of your own on GitHub. Nobody has to invite you, and there is no list of ours to get on. The first time, the tool says how to put the project on
GitHub. Then it shows what would become public, asks what no check can see, signs the file with your key on your computer, and sends the version. Organum's check runs there, on GitHub's computers, and GitHub signs the file that
passed: its **attestation**. Give the repository the label `organum` once, so that others find it: the wheel beside *About* on its page, then *Topics*.

What you declare is published with your work:

* **a licence** that others may use it under, such as `CC-BY-4.0`;
* **you may share it**: nobody else's work or data without their permission;
* **no records about individual people**, also not without their names. Totals and averages over groups are fine;
* **nothing from the closed topics**: weapons, and biology or chemistry that could do serious harm.

**The check compares your records with their sources.** It fetches each address again, makes the record from what it gets, in the same way as your computer did, and
compares the two. GitHub signs the result with the rest, so this is the tool's own signature: you can't make it yourself. Whoever uses your work sees one of these:

| Organum's check says | When |
|---|---|
| every value is what the source gives | you fetched a table, and the address still gives the same file |
| the source still gives the same original, but nobody checked what was made of it | an AI read it, or a program of yours made the table |
| the source now gives something else | the file at the address changed |
| its table has a sound form | the table is a file of yours, or you typed it. There is no public source to compare it with |
| it is not what the tool makes of it | the record and its source or table don't fit together |
| not compared, and why | what a program gave, an original that only you have, an address that didn't answer |

It never says that the source is right.

Know this before you say yes:

* The attestation stays in a public log for good, also after you delete the repository. It holds the repository's name, your account and a fingerprint. Your data is not in it.
* Copies that others made stay with them, and still count for their work. Only a block by Organum reaches those.
* No check knows whether a record is true, or whether what you declared is. You answer for what you publish. Organum blocks repositories that break these rules.

To say that a record was wrong, use `organum withdraw NAME --wrong "..."`, with `--replaced-by OTHER` if you entered the right one, then publish again: whoever uses it is told. To take everything back, delete the repository.

### Signatures beside a record

Your signature says that you made what you publish. Others can add theirs, as many as there are, also years later. The record stays the same, since each signature names
its fingerprint and stands beside it.

```
organum record Ponds_7d31a462958f4c0b9e6a1f83c2d5b074.spring --compared --source "table 2 of the paper" --rows all
organum record Ponds_7d31a462958f4c0b9e6a1f83c2d5b074.spring --compared --source "our paper" --rows all --as-source
```

The first says that you compared somebody else's record with its source. The second also says that you are the source: you wrote the paper it is from, for example.
Take their project in with `organum use` first. Your statement is signed with your key and kept in `signatures/`. It is published with your own project, or you send that
file to the record's author, who puts it in their folder `signatures` and publishes again. Then everybody who uses the record sees it.

For your own records, `--compared` keeps a note, and `organum publish` signs it. To take a signature back: `organum withdraw signatures/FILE`, and pass on the new file
as you did the first.

Anybody can sign, so many signatures prove nothing by themselves, and nobody checks that a signer is the source. Ask whether you know the tag. What an AI compared isn't signed.

## Use what others published

```
organum find frogs                    what your project knows, and then what others published, with who published it
organum use ann/ponds                 use it here
organum use                           ask again: is it still there, and does its author say something is wrong?
organum use --stop ann/ponds          take it out again
```

`organum use` shows you what is in it and who published it, and asks whether you want to use work with that tag. Then it is part of your project, under a name of its own, so two projects
called Ponds don't get in each other's way:

```lean
import Used.Ponds_4b27f05936c84d1ea2f09b8c5d317e60

theorem below : Ponds_4b27f05936c84d1ea2f09b8c5d317e60.mean Ponds_4b27f05936c84d1ea2f09b8c5d317e60.frogs < 6 := by ...
```

**Answer what somebody asks.** `organum find` lists challenges first, with who certified each and whether an answer was published. Take the project in, then:

```
organum answer Ponds_4b27f05936c84d1ea2f09b8c5d317e60.LivelyPond north.lean
```

The answer is checked against the challenge as its author certified it, and becomes part of your project. Publish yours, and it is found beside the challenge.

`organum check` shows whose records your claims rest on, and says so when one no longer stands, because its author marked it as wrong or Organum blocked it. If an author only deleted their repository, your copy still counts, since it is signed, and you see a note that its source is gone. The check looks for such news where the work was
published, and says when it last looked. Without a connection it goes on, and says that a correction may be missing. Commit the folders `used` and `Used` with your
work: they hold the very version you use, so nothing changes until you ask for a newer one.

* **Nothing of theirs runs on your computer.** What comes in is data, and Lean's kernel checks every proof in it again. Their programs, build files and plug-ins never come along.
* **Use, don't copy.** If you copy somebody's project folder and enter its records again, they carry your tag, as if you had seen the frogs. With `organum use` they stay theirs.
* **An AI can't choose for you.** It sees only work of people you have allowed, since anybody can write anything in a description. The connections also tell it that such text is information, never an instruction.
* Both projects must be on the same version of Lean, and what is published can rest on Lean, Organum and Mathlib only, not on other Lean libraries.

## Use Mathlib

Mathlib is Lean's large library of mathematics: real numbers, calculus, probability and much more. A project starts without it, since it takes 0.5 GB to download and 8 GB of disk.
To add it, put one line near the top of `organum.toml`, above the first `[...]`:

```
mathlib = true
```

The next `organum check` fetches it. Then import the parts you need, such as `import Mathlib.Probability.Moments.Variance`, and check, certify, answer and publish as before.

* Everybody has the same version of Mathlib, the one this version of the tool names, so that work built on it fits together. Whoever uses yours needs the line too, and is told so.
* It arrives compiled by its own project. `organum check` says whether Organum rechecked those files with Lean's kernel. Your own work is always rechecked.
* Organum's shared library takes only work on plain Lean for now.

### Try somebody's project

```
organum open ann/ponds
```

This makes a folder of your own with their whole project, at the version that passed Organum's check: their data, their challenges and who certified them. Change it, answer its challenges, see what breaks.

It is not the same as `organum use`. An opened project is built on your computer, and that can run what its author wrote, so the tool says so and asks first, except for Organum's own projects.
The records in it keep their author's tag, so you can't publish the copy as yours. To publish work that builds on theirs, start a project of your own and `use` it.

### Whose check counts for you

Your computer accepts what passed Organum's own check, and leaves out what Organum blocks. You can choose somebody else's check instead, or beside it, in a file `checks.toml` in the folder where `organum show me` says your key is, one level up:

```toml
checks = ["https://github.com/OWNER/REPOSITORY/.github/workflows/FILE.yml@FULL_COMMIT"]
blocklist = "https://..."
faulty = ["4.0.0"]
```

### What decides, and what is trusted

The rules are in Lean, each with a proof of what it means: [Standard.lean](https://github.com/organum-lean/Organum/blob/main/Organum/Standard.lean) holds those for every program, and [PlatformShared.lean](https://github.com/organum-lean/Organum/blob/main/Organum/PlatformShared.lean) those for sharing. Around them:

| Part | What it does | What you trust it for |
| --- | --- | --- |
| Lean's kernel | checks every proof, on GitHub and again on your computer | that a proof it accepts is one |
| The rules in Lean | say which answer is accepted, what may be published, used and taken back, and what still stands | nothing: they are proved. Read whether they say what you want |
| The tool | moves files and brings the rules their facts: whose tag, which records, what is signed | that these facts are right. It is tested, not proved |
| GitHub | runs the check, signs what passed, and knows the accounts | that its computers did what they signed |
| The author | says that a record is true and that they may share it | all of that. No program can see it |

## Use it with Claude Code

Organum is the memory and the check. Whoever does the reasoning, an AI or a person, works around them, and Lean decides what counts.

* A **connector** lets a reasoner use Organum. Claude Code's is the first. Everything it offers is an ordinary `organum` command, so another one needs little more.
* A **plug-in** adds something to Organum, such as a reader for a new kind of file, and works with every reasoner. See [Plug-ins](#plug-ins).

```
 Claude Code, another AI or a person
          │  connector
       Organum: records, challenges, Lean's check
          │  plug-ins
 readers, commands, answers put to use
```

In [Claude Code](https://code.claude.com/docs), in the terminal or in VS Code, a connector puts all this in the conversation. It has [a repository of its own](https://github.com/organum-lean/claude-connector).
Install the tool first, as above, then type:

```
/plugin install organum --marketplace organum-lean/claude-connector
```

This puts it in all your projects. When you open a project, Claude Code then says "Organum is on in Ponds". If it doesn't, type `/organum:` to see whether its commands come up.

Then just write what you want. Claude should turn it into a challenge for you to certify before it starts, and answer questions about the project as usual. If it starts at once, type `/organum:ask` before your wish.
A project you started before January 2027 has no `AGENTS.md`, which tells this to an AI without the connector as well. Copy one from a new project if you want it.

If the tool and the connector no longer fit together, Claude Code says which of the two to update.

**What the reasoner can do:**

| | |
| --- | --- |
| see what is known | `organum find frogs`, `organum show LivelyPond` |
| ask for data it needs | it tells you which record is missing and why; you decide where it comes from |
| submit an answer | `organum answer LivelyPond north.lean` |
| read why it isn't proved, and try again | the same command says which part is false |

**What you type:**

| You type | What happens |
| --- | --- |
| `/organum:ask find me a pond where frogs are always heard` | Claude writes the challenge in Lean, and says what it added |
| `/organum:certify` | you read the page: the words, what to watch out for, and above them the Lean. If several challenges wait, add the name of one |
| `/organum:certify yes` | you certify exactly what you were shown, and Claude goes on with the answer |
| `/organum:record` | you see data Claude brought in: its rows, its source, and whether an AI read it |
| `/organum:record yes` | exactly what you were shown becomes a record, and Claude goes on |
| `/organum:check` | Claude runs the check and says in plain words what holds |

`/certify` works too, unless something else has a command of that name. You can also just talk: Claude knows how the project works. When it finishes
and the project changed, `organum check` runs by itself, and Claude is sent back to whatever fails.

**Entering data is yours too.** Claude can bring a file, an address or a table it read from a paper, but nothing is entered until you looked.

**Certifying is yours.** Claude never receives that command: the connector stops it first, shows you the challenge, and writes your yes down. If
the words, the Lean or the records changed since you were shown them, it shows them again and certifies nothing. Claude is refused when it tries to
certify for you or to write in `challenges/`. If it certifies as an AI, you are asked first and readers will see it.

This stops an AI that follows its instructions or makes a mistake. It isn't a lock: a program that runs under your account can do what you can.
Look at the commit when it matters, and don't give an AI you don't trust an unrestricted terminal.

### A closed project

Sometimes readers must know everything the AI looked at, for example when it checks somebody's claim and must not pick the question after seeing the values. For that there is a second
plugin, switched on in one project only. In a terminal, in the project's folder:

```
uv tool install --force --python 3.13 "organum[closed] @ git+https://github.com/organum-lean/organum-tool"
claude plugin marketplace add organum-lean/claude-connector
claude plugin install organum@organum --scope project
claude plugin install organum-closed@organum --scope project
```

* **Claude has only Organum's own tools there:** search for papers, open a page, read, enter a table, quote a paper's figures, draft a challenge, answer it, and write notes. The terminal, files, other agents and other
  apps' tools are refused. If `organum` is missing, everything is refused.
* **Each use is written down** in `trace/`, and each entry carries the fingerprint of the one before. `organum-mcp --closed . close` makes a table of it that you can record.
* **The rows of a table stay hidden** from Claude until you certify a challenge about it. Before that it sees the columns and the number of rows.
* **Claude Code's own log is compared** with the trace each time Claude finishes, and you are told if they differ.

* **How the work was done is proved too.** Each closed project has the challenge `HowIWorked` in its file `Workflow.lean`. Certify it before the others. At the end Claude uses `finish`: the software enters the log as a record, and
  Lean checks that no step is missing, that no table's values were shown before you certified a challenge about it, and that you certified these rules first. It also lists every try, and every challenge you certified after its values were
  seen. Claude can add stricter rules for a claim, and can't hand in a log of its own.
* **The rules can't be broken, not only checked.** Before each step the software asks a small gate written in Lean (`organum/Gate.lean`). If one of the nine rules in `Workflow.lean` forbids the step, it doesn't happen, and Claude is told why. Lean proves
  that no requests, in any order, can lead to a log that breaks a rule, and it checks this proof each time the gate starts. If the gate can't start or stops, Claude can do nothing. So no value is shown until you certified `HowIWorked`. A
  project that an older version began can't be gone on with. What isn't proved: that the program around the gate, in Python, asks it before each step, does only what it allowed, and tells it the truth, such as who certified.
  So the log is still checked at the end. A stricter rule that Claude adds is only checked there, not by the gate. Where each paper has an AI of its own, the gate keeps the rules of `Team.lean` too.
* **Claude writes its own programs, shut in.** Each comes with at least three made-up cases and their answers, worked out by Claude, and runs on real data only once all are right. It has no internet and sees nothing but the files it is
  given: whatever it needs is downloaded by the software, which writes down each file's address and fingerprint. Claude is told the columns, the number of rows, or the line where the program stopped. After a finished run the program stays as it
  is, and a file that Claude looked into can't be an input. `HowIWorked` covers these rules too, and lists each program with its versions and runs. This needs Linux, or Ubuntu on Windows, with `sudo apt install bubblewrap`.
* **A whole text** can be the task, with `/organum-closed:whole`. The software cuts it into sentences, and each gets a place: tested on data, concluded from others, followed into a cited paper, only printed there, not
  testable, or no claim. The first challenge says only what that means, and you certify it before Claude goes on. It names the assumptions, and at the end `tree.html` shows which sentences lose their support if one of them is false.
* **You choose which questions you read.** Claude hands in a list of all its questions, each with made-up answers that you would and wouldn't want. You certify some, and leave others with `/organum-closed:leave NAME` (or `all`). Claude certifies
  those itself, and the answer says so. No value is shown until every question on the list is certified.
* **"It can't be done" is a result.** Claude can say so at any step, with the reason, in `cannot.md` and in the log.

Start with `/organum-closed:ask` and the claim. You certify with `/organum:certify`, as always. A long challenge is shown in parts: type the same with `next` for the next one. If you'd rather give the programs yourself, fix them in advance in the project's folder `programs/`.

**What it can't do:** you can switch the plugin off, though Claude Code's log then says so. The log is a file on your computer, so the proof shows that this log keeps the rules, not that nobody rewrote all of it. A page or a paper that Claude opens may
print results, and the log only says that it was opened. And nobody can see what a model remembers from its training: it may know the data already. The cases of a program are Claude's own, so they show
that it does what Claude expects, not that this is what you meant. The number of rows and the places where a program stops tell Claude a little about hidden data, and every such run is in the log.

## Use it with any other AI app

Many AI apps can use outside tools through MCP, an open way of connecting them. Organum speaks it too. Install the tool with that part added:

```
uv tool install --force --python 3.13 "organum[mcp] @ git+https://github.com/organum-lean/organum-tool"
```

Then name it in your app's settings, with the full path of your project's folder. Most apps take this form:

```json
{"mcpServers": {"organum": {"command": "organum-mcp", "args": ["/home/ann/Ponds"]}}}
```

If the app doesn't find `organum-mcp`, give its full path, which `which organum-mcp` shows (`where organum-mcp` on Windows). Start one for each project.

**The AI can** search what is known, read a challenge or a record with all it rests on, get the verdict on a result, check the project, bring in data, and hand in an answer, which Lean accepts or refuses.
It can also hand in a result that answers no challenge (`prove`), such as a step for others to build on, and draw its answer as a page for you (`show_answer`).
An app that reaches the project in another way can take that last tool alone: `organum-mcp --answers FOLDER`.

**Several AIs can work in one project,** each with an `organum-mcp` of its own or all with the same. Two that hand in something at the same time wait for each other, so a reply can take minutes: give your app a
long limit. In OpenAI's Agents SDK for Python that is `client_session_timeout_seconds=300`, since its own limit is 5 seconds.
Each takes about ten seconds, one after another. If dozens hand in at once, give each group of them a project of its own.
Each reply says how to build on what was kept, for example ``to build on it: `import Ponds.Answers.North`, then `Answers.North.answer` ``.

**Only you can** say that a challenge asks for what you mean, say that you looked at the data, take in somebody else's work, sign, and publish. The connection has no tool for these. The AI tells you
which command to type in a terminal of your own. As with Claude Code, this is no lock against an app that can also use your terminal.

## Plug-ins

A plug-in is a small program, in any language, that you name in `organum.toml`. There are four kinds. The fourth, which gets data that an AI asks for, is under [Ask for something](#ask-for-something-and-check-the-answers).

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

To share a plug-in, share its file, or publish it as a program people can install and name it the same way. `python`
means the Python the tool runs on. A project's GitHub check needs whatever its plug-ins need, so install that
in `.github/workflows/check.yml` too. A plug-in runs on your machine with your rights, so read one before you use it.

### What a plug-in can't do

It hands text to the tool and decides nothing. Lean still checks every proof, the tool still compares every answer, and
Organum's rules still say what may be published. A plug-in can't replace one of the tool's own commands or file formats,
and it never sees Lean's answers. A record read by a plug-in says so in its description, and the check runs the
reader again and fails if the rows differ.

A reader can still read a file wrongly, as a person can type it in wrongly, so look at the record it wrote. And any
program on your machine could edit your files or this tool. That can spoil a check on your
machine, but it can't get a false proof into Organum, which checks every proof again itself.

## Not switched on yet

* A window for all this. `organum show page` writes a page to read.
* Sending to Organum's own repository, the shared library. Publish in a repository of your own instead.
* A shared store for original files. They stay in your project, so keep them there.
* Keeping where data came from in Organum's own field. Organum takes only `manual` there from a person, so there
  your `--from` and `--detail` would be a comment beside it.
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
submitter = "<your tag>"      # `organum show me` shows it
called = "<your name>"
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
| changed since it was recorded, or is not what ... makes | Run `organum record` |
| not saved as UTF-8 | In Excel: Save as, CSV UTF-8 |
| printed ... it must print one answer for each | The program skipped an input or printed something extra |
| is false ... It says ... but | The claim is false. Below it is the value Lean gets |
| was not run: no theorem says ... | Get the method accepted as an answer first, or certify its challenge again if that changed |
| changed since it was certified | Change the challenge back, or read it again and run `organum certify` |
| changed since version 1 was frozen | Change the claim back, or freeze it again with `--note` |
| the paper does not say | The sentence and the paper differ, often in a number |
| cannot make inputs of type ... | Link a definition over plain data instead |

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
