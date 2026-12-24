"""The local project: its settings (organum.toml), its Lean files, and what Lean says they declare."""
import json, os, re, shutil, subprocess, tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent


OWN = {"new", "record", "retract", "remove", "check", "log", "push"}      # commands no plugin can replace


class Problem(Exception):
    """Something the person has to fix; printed without a traceback."""


class Project:
    def __init__(self, root=None):
        here = Path(root or ".").resolve()
        self.root = next((d for d in ([here] if root else [here, *here.parents]) if (d / "organum.toml").is_file()), here)
        settings = self.root / "organum.toml"
        if not settings.is_file():
            raise Problem("no organum.toml here. Start a project with `organum new NAME`, or go to its folder.")
        try:
            t = tomllib.loads(settings.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as e:
            raise Problem(f"organum.toml: {e}")
        self.name = t.get("name", "")
        if not re.fullmatch(r"[A-Z]\w*", self.name):
            raise Problem("organum.toml: `name` must be a capitalised word, such as \"Ponds\"")
        self.submitter = t.get("submitter", "")
        self.lean = t.get("lean", [self.name])          # the project's Lean libraries
        self.software = t.get("software", [])           # Python files that use `follows`
        self.records = t.get("records", [])
        self.readers = {k.lower().lstrip("."): v for k, v in t.get("read", {}).items()}      # plugins, see plugins.py
        self.commands = t.get("commands", {})
        taken = OWN & set(self.commands)
        if taken: raise Problem(f"organum.toml: `{min(taken)}` is the tool's own command; give yours another name")
        self.links = t.get("follows", [])
        self.last_check = self.root / ".organum" / "check.json"

    def modules(self):
        """Every Lean module of the project, by name."""
        out = {}
        for lib in self.lean:
            if (self.root / f"{lib}.lean").is_file():
                out[lib] = self.root / f"{lib}.lean"
            for f in sorted((self.root / lib).rglob("*.lean")):
                out[".".join(f.relative_to(self.root).with_suffix("").parts)] = f
        return out

    def lean_json(self, script, *args):
        """Run a Lean script on the built project; the JSON lines it prints."""
        out = run(["lake", "env", "lean", "--run", str(script), *args], self.root)
        if out.returncode:
            raise Problem("could not read the built files:\n" + (out.stderr + out.stdout).strip())
        return [json.loads(l) for l in out.stdout.splitlines() if l.startswith("{")]

    def index(self, entries):
        """One dict per declaration, as Organum's own script `entries` reads them. Build first."""
        index = [e for e in self.lean_json(entries, *self.modules()) if "name" in e]
        out = [e["name"] for e in index if not e["name"].startswith("Organum.")]     # the script follows only these
        if out:
            raise Problem(f"put every declaration in the namespace Organum.{self.name}, or another one under Organum. Outside it:\n  "
                          + "\n  ".join(out[:10]))
        return index


def find_lean():
    """Lean's installer puts it here; a terminal opened before that does not know."""
    if not shutil.which("lake"):
        os.environ["PATH"] += os.pathsep + str(Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan") / "bin")


def run(cmd, cwd, **kw):
    cmd = [shutil.which(cmd[0]) or cmd[0], *cmd[1:]] if cmd[0] == "lake" else cmd
    try:
        return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf-8", **kw)
    except FileNotFoundError:
        raise Problem(f"`{cmd[0]}` not found. " + ("Install Lean: https://lean-lang.org/install/" if cmd[0] == "lake" else ""))


def build(cwd):
    """`lake build`, showing only what went wrong."""
    out = run(["lake", "build"], cwd)
    if out.returncode:
        text = (out.stdout + out.stderr).splitlines()
        first = next((i for i, l in enumerate(text) if re.search(r"^(✖|error)", l)), 0)
        raise Problem("Lean does not accept the project:\n" + "\n".join(text[first:first + 40]))


def write(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
