# What an AI must not do

Two programs for Claude Code on Linux or WSL2. They need Lean, `bubblewrap` and `socat`.

* `keep_key.py`: programs that Claude starts can use a key, and Claude can't see it. Claude Code's own sandbox does the work.
* `fair.py`: tests that can't change once the run has begun, every test and try counted and told, hidden answers that stay hidden until the run is over. `Fair.lean` decides and keeps the count, and holds the proofs.

`workplace/` is an Organum project. `Model.lean` puts the promises of the tools together (`KeyIsSafe`), `data/promises.csv` says why each promise is believed, `Fair.lean` holds the three rules. Its challenges wait for a person to certify them; `answers/` has the answers to hand in after that.

`python3 test.py` tries `fair.py` with a scripted AI that attempts what it must not do.

What no proof says: that these programs do what Lean allowed, that each tool keeps its promise, and that there is no way around them that nobody thought of.
