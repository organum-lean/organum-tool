# Cases for any program that follows the rules

Each file here is one small question with the right answer, so that anybody can try whether a program follows the same rules as this tool. To try one:

```
python cases/run.py PROGRAM
```

`PROGRAM` is run once for each case, with the path of the case behind it. It prints one line of JSON last. For this tool it is `python -m organum.case`. `--only answer/` in front of the program tries only the cases with that in their name.

A case says in `about` what it is about, in `kind` and `given` what is asked, and in `expect` what the program must print. Everything in `expect` must be there. A program that refuses may add why, for a person to read.

| Kind | What is given | What the program prints |
|---|---|---|
| `answer` | Lean files: a `library` with records and a challenge, the library as it was when the challenge was `certified` (or null), the text of an `answer`, and the records that whoever entered them marked as `wrong` | `verdict`; if it accepts, the `records` it rests on and which of them `ran`, so are what a program gave |
| `result` | a `library` with a theorem called `name`, who `certified` which challenge, and what people `said` against a record, a certification, a definition or a statement | `verdict`, which is one of three here; the records that the statement `uses` and those in the `proof_only`; the figures `typed` into the statement and its definitions; what each record was `made_from`; `words_certified`, `certified_by` and `certified_by_ai`; `objections` and `notices` |
| `fingerprint` | a `library` and the `name` of a record or a challenge in it | `fingerprint` |
| `intake` | how a record came in | `verdict`, and whether a program `ran` |
| `run` | the details of a program's run | `verdict` |
| `mark` | a record's `owner`, and somebody's mark that the record is wrong | `verdict`, and whether the mark `counts` for everybody |
| `tag` | a public key | `tag` |
| `signed` | the text of an `entry` and a `signature` | `verdict`: whether its maker signed it, with a key that belongs to their tag |
| `key` | the keys `known` for a tag (one list, or several that part from each other), those that some work `offered`, and the `time` when it was signed. `bySpare` says that the spare key announced a key, and not the key before it | `verdict` |
| `file` | a published file, in base64, before anybody else has checked it | `verdict`, and the fingerprint of its `entry` |

A verdict is `accept` or `refuse`. In the cases of kind `result` it is `not proved from its records`, `proved from its records` or `accepted`, which also says that the theorem answers a certified challenge.

In those cases everybody is named by a tag, and the tag in the library's records is that of its maker. What others said is signed by them, unless `signed` is false: then it is only the maker's word that they said it. `library` in a certification is the library as it was at that time. What somebody said is `wrong`, about a record or a certification, or `fails`, which is a notice about a definition or a statement. `certified_by` lists whose certifications stand, and `certified_by_ai` the names of the AIs among them. Lists are in alphabetical order.

An answer is a Lean text that is read after the library and inside its names, and the theorem that answers is called `answer`.

The cases show that a program does what these examples ask. They don't show that it is right in every other case.

`make.py` writes the cases. To propose a new one, add it there.
