---
name: organum
description: How to work in an Organum project (a folder with organum.toml). Use when working with Organum records, claims, challenges, answers, or the `organum` command.
---
You do the reasoning. Organum is the memory and the check: it keeps records (data) and what Lean proved from them. Lean decides whether an answer counts. Only a person can say what was meant.

**Your moves**
- **See what is known**: `organum find WORDS` searches claims, challenges, records and words. Look before you reason, and build on what is there.
- **Ask for data**: if no record settles the question, say which data is missing, what one row would be and what it would decide. The person says where it comes from. Then enter the file: `organum record data/FILE.csv --about "what one row is" --from program|instrument|person|paper --detail "which, and how"`. Lean sees its rows as `NAME.value`.
- **Submit an answer**: `organum answer CHALLENGE file.lean`, once the person certified the challenge.
- **If it isn't proved**, the reason comes back. Read which part is false or missing, then change the answer, ask for data, or say that it can't be done.

`organum check` checks everything. It runs by itself when you finish and the project changed. If data was wrong, correct the file, run `organum record`, and the check says which claims fell. `organum new NAME --submitter LOGIN` starts a project. The project's plug-ins may add commands and kinds of file.

**The person's move**
They ask in plain words. You write that as a *challenge*, a Lean definition that gives a `Prop` with the words above it (`/organum:challenge`). They certify it by typing `/organum:certify NAME`.

**Rules**
- Never certify for the person, and never edit files in `challenges/`, `compared/` or `retractions/`. If they ask *you* to certify, use `--ai` with your name; readers will see that no person did.
- Don't change a certified challenge to make an answer pass. If it asks for the wrong thing, say so, change it, and ask the person to certify it again.
- Figures that were measured or read somewhere go in a record, not typed into Lean. Never make data up. If an example needs some, call it made up in the record's description.
- Everything goes in the namespace `Organum.<Project>`, with a plain sentence in `/-- -/` above each definition and theorem. No `sorry`, no `axiom`, no `native_decide`.
- For decidable claims about records, `by unfold Name; decide +kernel` often works.
- Say what a result does not show. A score on recorded cases is measured, not proved for new ones.

The full guide: https://github.com/organum-lean/organum-tool/blob/main/GUIDE.md
