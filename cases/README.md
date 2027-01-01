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
| `fingerprint` | a `library` and the `name` of a record or a challenge in it | `fingerprint` |
| `intake` | how a record came in | `verdict`, and whether a program `ran` |
| `run` | the details of a program's run | `verdict` |
| `mark` | a record's `owner`, and somebody's mark that the record is wrong | `verdict`, and whether the mark `counts` for everybody |
| `tag` | a public key | `tag` |
| `signed` | the text of an `entry` and a `signature` | `verdict`: whether its maker signed it, with a key that belongs to their tag |
| `key` | the keys `known` for a tag (one list, or several that part from each other), those that some work `offered`, and the `time` when it was signed. `bySpare` says that the spare key announced a key, and not the key before it | `verdict` |
| `file` | a published file, in base64, before anybody else has checked it | `verdict`, and the fingerprint of its `entry` |

A verdict is `accept` or `refuse`. An answer is a Lean text that is read after the library and inside its names, and the theorem that answers is called `answer`.

The cases show that a program does what these examples ask. They don't show that it is right in every other case.

`make.py` writes the cases. To propose a new one, add it there.
