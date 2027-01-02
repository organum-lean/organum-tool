# organum

Say what you want in plain words, check one page, and get an answer that Lean checked, with the records it rests on. If a record turns out to be
wrong, you see which results no longer hold. Everything stays on your computer until you publish it.

## Install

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

## Try it first: correct a number

```
organum new Ponds --called "Your name"
cd Ponds
organum check
```

If you have Claude Code, the first command offers to add Organum to it. The new project holds a small example: frogs counted by ear (`data/counts.csv`), three claims about them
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

## Ask for something

In the same folder, start [Claude Code](https://code.claude.com/docs) by typing `claude`. Then:

**1. Write what you want,** such as "Name a pond where at least 4 frogs were heard at every visit". Claude writes your wish in Lean, and says what it added.

**2. Check one page.** Type `/organum:certify`. You see your wish as it will be checked, the records it is about, and what to watch out for. If that is what you want, type `/organum:certify yes`.

**3. Get the answer.** Claude works on it, and Lean decides whether it counts:

```
✓ accepted: LivelyPond "north"
  rests on: counts
```

To use your own data, tell Claude where the file is. You see its rows, and `/organum:record yes` makes it a record.

You don't need Claude Code: [any other AI app](GUIDE.md#use-it-with-any-other-ai-app) works, and so does [typing the commands yourself](GUIDE.md#ask-for-something-and-check-the-answers).

## When you need more

* [Correct a mistake](GUIDE.md#correct-a-mistake), and see what falls with it
* [Publish](GUIDE.md#publish-so-that-others-can-use-your-work), and [use what others published](GUIDE.md#use-what-others-published)
* [Tie a paper to its claims](GUIDE.md#tie-your-paper-to-its-claims), or [software to its definitions](GUIDE.md#link-your-software)
* [Show everything the AI looked at](GUIDE.md#a-closed-project), if readers have to know that
* [All the rest](GUIDE.md), and [what is proved and what is trusted](GUIDE.md#the-platform-is-lean)
