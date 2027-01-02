# organum

Say what you want in plain words, check one page, and get an answer that Lean checked, with the records it rests on. If a record turns out to be
wrong, you see which results no longer hold. Everything stays on your computer until you publish it.

## Start

**1. Install it.** On Windows, in PowerShell:

```
powershell -ExecutionPolicy ByPass -c "irm https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.ps1 | iex"
```

On macOS and Linux:

```
curl -LsSf https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.sh | sh
```

This also installs [Lean](https://lean-lang.org/install/) and [uv](https://docs.astral.sh/uv/) if you don't have them ([other ways](GUIDE.md#install)).
Then open a new terminal. The first command also compiles the platform's Lean program, once.

**2. Start a project,** and open it in [Claude Code](https://code.claude.com/docs). The first command offers to add Organum to Claude Code.

```
organum new Ponds
cd Ponds
claude
```

**3. Write what you want,** such as "Name a pond where at least 4 frogs were heard at every visit". The new project holds a small table of frogs, so you can try it right away.
Claude writes your wish in Lean, and says what it added.

**4. Check one page.** Type `/organum:certify`. You see your wish as it will be checked, the records it is about, and what to watch out for. If that is what you want, type `/organum:certify yes`.

**5. Get the answer.** Claude works on it, and Lean decides whether it counts:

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
