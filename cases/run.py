"""Try any program against the cases in this folder: `python cases/run.py PROGRAM [ARGUMENTS]`, for this tool `python cases/run.py python -m organum.case`.
The program gets the path of one case as its last argument and prints what it finds as JSON on its last line. What each kind of case asks is in README.md.
`--only WORD` tries the cases with that word in their name."""

import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")  # Windows would refuse a mark such as ✗ here
args, only = sys.argv[1:], ""
if args[:1] == ["--only"]:
    only, args = args[1], args[2:]
if not args:
    sys.exit(__doc__)
cases = [
    f
    for f in sorted(Path(__file__).resolve().parent.glob("*/*.json"))
    if only in f"{f.parent.name}/{f.stem}"
]


def tried(f):
    want = json.loads(f.read_text(encoding="utf-8"))["expect"]
    out = subprocess.run(
        [*args, str(f)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env={**os.environ, "PYTHONUTF8": "1"},
    )
    try:
        got = json.loads(out.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        got = {"verdict": "nothing", "why": (out.stderr or out.stdout).strip()[-300:]}
    ok = isinstance(got, dict) and all(got.get(k) == v for k, v in want.items())
    print(
        f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.stem}"
        + (
            f": {str(got.get('why', ''))[-200:]}" * (got.get("verdict") == "refuse")
            if ok
            else f"\n     expected {json.dumps(want)}\n     got      {json.dumps(got)}"
        ),
        flush=True,
    )
    return ok


with ThreadPoolExecutor(os.cpu_count()) as pool:
    bad = [*pool.map(tried, cases)].count(False)
print(f"{len(cases) - bad} of {len(cases)} cases are answered as the rules say")
sys.exit(bool(bad) or not cases)
