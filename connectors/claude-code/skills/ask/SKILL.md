---
name: ask
description: Turn what the person wants into an Organum challenge in Lean, ready for them to certify.
argument-hint: what you want, in your own words
---
The person wants: $ARGUMENTS

Write it as an Organum challenge in this project. The organum skill has the rules.

1. Run `organum find` with the words that matter, and use the records and definitions that are there.
2. In a Lean file of the project, such as `NAME/Asked/YourName.lean` beside its other files, write one definition that gives a `Prop`, with one or two plain sentences above it that say exactly what the Lean says. Its inputs are what an answer has to provide.
3. Look for answers that would satisfy the Lean but not the person: an empty list, a division by zero, a missing condition. Add what is needed, and say it in the sentences too.
   Lean can't tell what words mean: a sentence can say one thing and carry the label of another. If an answer brings text of its own, such as a policy, fix the exact wording where the person gave it, and tell them which words only they can judge.
4. Run `organum check`.
5. Tell the person, briefly: what you added that they didn't say, and what the Lean leaves open. Don't work out an answer or hint at one. Then ask them to type `/organum:certify NAME`, with the real name.

Don't certify it, and don't answer it before they have.
