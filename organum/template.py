"""The files of a new project: a small example, entered by hand, that already checks."""

import importlib.metadata, json


def tool():
    """Where to install the tool from: the very version that is running, if pip got it from Git."""
    try: commit = json.loads(importlib.metadata.distribution("organum").read_text("direct_url.json") or "{}").get("vcs_info", {}).get("commit_id")
    except importlib.metadata.PackageNotFoundError: commit = None
    return f"git+https://github.com/organum-lean/organum-tool@{commit or 'main'}"


def template(name, submitter, called):
    return {
        "organum.toml": f"""# Settings of this Organum project.
name = "{name}"
submitter = "{submitter}"      # your GitHub account, by its number, since names can change. Every record carries it
called = "{called}"      # only for people to read
software = ["analysis.py"]      # Python files whose functions follow Lean definitions

# One entry per data file. `from` is program, instrument, person or paper.
[[records]]
name = "counts"
file = "data/counts.csv"
about = "Frogs heard at a pond, one row per visit"
from = "person"
detail = "counted by ear for ten minutes after sunset (made-up example)"
""",
        "data/counts.csv": "pond,frogs,rain_mm\nnorth,4,0\nnorth,7,2.5\nsouth,3,0\nsouth,6,1.2\n",
        f"{name}/Claims.lean": f"""import {name}.Data.Counts

/-! The words and claims of this project. -/

namespace Organum.{name}

/-- the mean of a list of numbers; 0 for an empty list. -/
def mean (l : List Rat) : Rat := l.sum / l.length

/-- the frogs heard at each visit. -/
def frogs : List Rat := counts.value.map (fun r => (r.frogs : Rat))

/-- five frogs were heard per visit on average. -/
theorem mean_frogs : mean frogs = 5 := by decide +kernel

end Organum.{name}
""",
        "analysis.py": """from organum import follows


@follows("mean", data="frogs")
def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0
""",
        "lakefile.toml": f"""name = "{name.lower()}"
defaultTargets = ["{name}"]

[[require]]
name = "organum"
git = "https://github.com/organum-lean/Organum"
rev = "v0.2.0"

[[lean_lib]]
name = "{name}"
globs = ["{name}.+"]
""",
        "lean-toolchain": "leanprover/lean4:v4.37.0-rc2\n",
        ".gitignore": ".lake/\n.organum/\n__pycache__/\n",
        ".gitattributes": "# a record names its file by the hash of its bytes, so Git must not touch them\ndata/** -text\n",
        ".github/workflows/check.yml": f"""name: Organum
on: [push, pull_request]
permissions:
  contents: read
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: leanprover/lean-action@v1
        with:
          auto-config: false
          build: false
      - uses: actions/setup-python@v5
        with:
          python-version: "3.13"
      - run: pip install "{tool()}"
      - run: organum check
""",
    }
