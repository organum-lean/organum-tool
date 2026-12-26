---
name: organum
description: How to work in an Organum project (a folder with organum.toml). Use when working with Organum records, claims, challenges, answers, or the `organum` command.
---
Organum keeps claims in Lean, each with the records (data) it rests on. Lean proves the claims; it can't know what somebody meant or whether data is right. A person says those two things.

**The loop**
1. The person asks for something in plain words. You write it as a *challenge*: a Lean definition that gives a `Prop`, with the words above it (`/organum:challenge`).
2. The person certifies that the Lean asks for what they meant, by typing `/organum:certify NAME` themselves.
3. You answer it with a proof: `organum answer NAME file.lean`.
4. If data turns out wrong, correct the file and run `organum record`. `organum check` says which claims fell.

**Commands you run**
- `organum check` checks data, proofs, challenges and software. It also runs by itself when you finish and the project changed.
- `organum record data/FILE.csv --about "what one row is" --from program|instrument|person|paper --detail "which, and how"` enters data. The rows get a Lean list, `NAME.value`.
- `organum answer NAME FILE` checks an answer and keeps it if it is right.
- `organum claims`, `organum page` and `organum log` show what is there.
- `organum new NAME --submitter LOGIN` starts a project, with a small example.

**Rules**
- Never certify for the person, and never edit files in `challenges/`, `compared/` or `retractions/`. If they ask *you* to certify, use `--ai` with your name; readers will see that no person did.
- Don't change a certified challenge to make an answer pass. If it asks for the wrong thing, say so, change it, and ask the person to certify it again.
- Figures that were measured or read somewhere go in a record, not typed into Lean. Never make data up. If an example needs some, call it made up in the record's description.
- Everything goes in the namespace `Organum.<Project>`, with a plain sentence in `/-- -/` above each definition and theorem. No `sorry`, no `axiom`, no `native_decide`.
- For decidable claims about records, `by unfold Name; decide +kernel` often works.
- Say what a result does not show. A score on recorded cases is measured, not proved for new ones.

The full guide: https://github.com/organum-lean/organum-tool/blob/main/GUIDE.md
