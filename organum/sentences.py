"""Ties sentences of a paper to claims: each listed sentence must be in the text, with the numbers its theorems state.

The list has one sentence per line, as the paper has it, with each proved number replaced by its theorem:
`{name}`, `{name.2}` for the second number of a statement, `{|name|}` where the paper leaves out a sign.
`[name, name] sentence` ties a sentence to claims that give it no number. A line starting with `! ` is a known difference."""

import re

from .project import Problem

REF = re.compile(r"\{(\|?)([^\W\d][\w'.]*?)(?:\.(\d+))?\|?\}")
flat = lambda s: re.sub(r"\s+", " ", s).strip()


def compare(p, told):
    """(the sentences, each with its text, claims and line; what is wrong)."""
    text = p.paper.get("text", [])
    files = p.paper_files()
    if not p.paper:
        return [], []
    if "sentences" not in p.paper or not text:
        raise Problem(
            "organum.toml: [paper] needs `text`, the files of the paper, and `sentences`, the list to look for in them"
        )
    listed = p.root / p.paper["sentences"]
    if not listed.is_file():
        raise Problem(f"organum.toml: no file {p.paper['sentences']}")
    paper = flat(" ".join(f.read_text(encoding="utf-8") for f in files if f != listed))
    theorems = {n for n, d in told.items() if "says" in d}
    out, bad = [], []

    def find(name):
        full = [t for t in theorems if t == name or t.endswith("." + name)]
        if len(full) != 1:
            raise Problem(
                f"no theorem {name}"
                if not full
                else f"{name} may be {' or '.join(sorted(full))}: write more of its name"
            )
        return full[0]

    def fill(line, used):
        def one(m):
            absolute, name, k = m[1], find(m[2]), int(m[3] or 1)
            numbers = told[name].get("numbers", [])
            if not 1 <= k <= len(numbers):
                raise Problem(f"{m[2]} states {len(numbers)} numbers; there is no number {k}")
            used.append(name)
            value = numbers[k - 1]
            sign, digits = (value[0], value[1:]) if value[0] in "+-" else ("", value)
            before = line[m.start() - 1] if m.start() else ""
            if not absolute and (before if before and before in "+-" else "") != sign:
                raise Problem(
                    f"{m[2]} is {value}: write its sign in the line, or {{|{m[2]}|}} if the paper leaves it out"
                )
            return digits

        return REF.sub(one, line)

    for i, line in enumerate(listed.read_text(encoding="utf-8").splitlines(), 1):
        known, line = line.startswith("! "), line.removeprefix("! ").strip()
        if not line or line.startswith("#"):
            continue
        where, used = f"{p.paper['sentences']}, line {i}", []
        try:
            if m := re.match(r"\[([^\]]+)\]\s+", line):
                used += [find(n.strip()) for n in m[1].split(",")]
                line = line[m.end() :]
            said = flat(fill(line, used))
        except Problem as e:
            bad.append(f"{where}: {e}")
            continue
        if not used:
            bad.append(f"{where}: names no claim")
            continue
        there = said in paper
        if known and there:
            bad.append(f'{where}: no longer a difference, take the "! " off')
        elif not known and not there:
            bad.append(f"{where}: the paper does not say: {said}")
        out.append({"text": said, "claims": sorted(set(used)), "known_difference": known})
    return out, bad
