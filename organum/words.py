"""Lean in plain words, by the fixed rules of Words.lean. No AI takes part, so the same Lean always gives the same words.

A page is what Words.lean prints for one name, with the Lean it was made from in `lean`. Whoever draws it has to keep four things apart:
words of a rule, somebody's own name for a definition (which proves nothing about what it stands for), what its author says of it
(`says`), and a gap, where the Lean itself stands."""
import json

from .project import HERE, Problem, run


def read(p, names):
    """The pages of these names and of every definition they rest on, by full name. Build the project first."""
    mods = p.modules()
    out = run(["lake", "env", "lean", "--run", str(HERE / "Words.lean"), *p.all_modules(), "--", *names], p.root)
    if out.returncode: raise Problem("could not put the Lean into words:\n" + (out.stderr + out.stdout).strip()[-800:])
    pages = {}
    for line in out.stdout.splitlines():
        if not line.startswith("{"): continue
        page = json.loads(line)
        if page.get("lines") and page["module"] in mods:
            page["lean"] = "\n".join(mods[page["module"]].read_text(encoding="utf-8").splitlines()[page["lines"][0] - 1:page["lines"][1]])
        pages[page["name"]] = page
    return pages


def line(pieces):
    """One line for a terminal: names in quotes, gaps in brackets that Lean doesn't use."""
    return "".join({"name": f"‘{x[1]}’", "lean": f"⟦{x[1]}⟧"}.get(x[0], x[1]) for x in pieces)


def text(page):
    """A page for a terminal."""
    if "failed" in page: return f"{page['name']} could not be put into words: {page['failed']}"
    out = []

    def draw(blocks, deep):
        for b in blocks:
            out.append("  " * deep + "- " + line(b["line"]))
            draw(b["below"], deep + 1)

    takes = lambda ts: ", ".join(f"{t['name']} ({line(t['type'])})" for t in ts)
    if page["takes"]: out.append("For " + takes(page["takes"]) + ":")
    draw(page["words"], 1)
    for part in page.get("parts", []):
        out.append(f"‘{part['name']}’" + (f", for {takes(part['takes'])}" if part["takes"] else "") + ":")
        draw(part["words"], 1)
    out += [f"Note: {n}" for n in page["notes"]]
    if page.get("same") is False: out.append("! Lean could not confirm that these words are about the same statement. Read the Lean")
    if page["gaps"]: out.append(f"! {page['gaps']} part{'s' if page['gaps'] > 1 else ''} without a rule, shown as Lean in ⟦ ⟧")
    if page["left"]: out.append("! Not shown above: " + ", ".join(page["left"]))
    return "\n".join(out)
