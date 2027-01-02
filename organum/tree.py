"""A text cut into sentences, and the tree of a formalized text as a page."""

import html
import json
import re

SHORT = r"(?:e\.g|i\.e|cf|vs|al|etc|ca|approx|resp|no|nos|fig|figs|eq|eqs|ref|refs|sec|tab|suppl|sp|spp|subsp|str|dr|prof|mr|ms|mrs|st|vol|pp|p|ed|eds|inc|ltd|jan|feb|mar|apr|jun|jul|aug|sep|sept|oct|nov|dec|[a-z])"


def cut(text):
    """The sentences of a text. A line that ends without a full stop goes on in the next one only if that begins with a small letter. Nothing with a letter or digit in it is dropped."""
    lines, out = [], []
    for l in (" ".join(l.split()) for l in text.split("\n")):
        if not l:
            lines.append("")
            continue
        if lines and lines[-1] and (re.match(r"[a-z(,;)]", l) or lines[-1][-1] in ",;-–("):
            lines[-1] += ("" if re.search(r"[a-z]-$", lines[-1]) else " ") + l
        else:
            lines.append(l)
    for l in lines:
        start = 0
        for m in re.finditer(
            r"[.!?][\"'”’)\]]*(?:\s*\[[\d,\s–-]+\])?\s+(?=[\"'“‘(\[]?[A-Z0-9])", l
        ):
            before = l[start : m.start() + 1]
            if l[m.start()] == "." and re.search(rf"(?i)(?:^|[\s(\[.]){SHORT}\.$", before):
                continue
            out.append(l[start : m.end()].strip())
            start = m.end()
        out.append(l[start:].strip())
    return [x for x in out if re.search(r"\w", x)]


def read(text):
    """The lines that Lean printed (`pageOf` in Task.lean)."""
    return [
        json.loads(re.sub(r"\\x([0-9a-f]{2})", r"\\u00\1", l))
        for l in text.splitlines()
        if l.startswith("[")
    ]


KINDS = {
    "tested": (
        "Answered from data",
        "asked of data and answered, with a proof in Lean. The answer can go against the sentence",
    ),
    "derived": (
        "Concluded",
        "follows from other sentences, some only with an assumption. Lean checked the step",
    ),
    "follows": ("Followed", "rests on cited papers, whose sentences have places of their own"),
    "printed": ("Only printed", "a source says it, and nobody looked behind it"),
    "cannot": ("Can't be tested", "it claims something that wasn't tested"),
    "noClaim": ("No claim", "says nothing about the world. Read these: a claim could hide here"),
}


def show(name, lines, asked):
    """The tree as Markdown and as a page. `asked` has, for each tested place in order, its challenge and who certified it."""
    asked, places = list(asked), []
    for k, x, *more in lines:
        if k == "place":
            source, n, words, depth, kind, why, says = x
            places.append(
                {
                    "ref": f"{source} {n}",
                    "words": words,
                    "depth": int(depth),
                    "kind": kind,
                    "why": why,
                    "says": says,
                    "fails": kind in ("tested", "derived") and says.startswith("NO:"),
                    "assumes": more[0],
                    "needs": more[1],
                    "asked": asked.pop(0) if kind in ("tested", "derived") and asked else None,
                }
            )
    taken = [x for k, x, *_ in lines if k == "assumption"]
    without = [
        (x[0], [y for y in more[0] if y != x[0]]) for k, x, *more in lines if k == "without"
    ]  # the sentence that is taken as false isn't one of those that fall with it
    top, by = [p for p in places if not p["depth"]], {p["ref"]: p for p in places}
    down = {p["ref"] for p in places if p["fails"]}
    while new := {p["ref"] for p in places if p["ref"] not in down and down & set(p["needs"])}:
        down |= new
    fails, lost = (
        [p["ref"] for p in places if p["fails"]],
        [p["ref"] for p in places if p["ref"] in down and not p["fails"]],
    )
    label = lambda p: (
        KINDS[p["kind"]][0]
        + (
            ", and it fails"
            if p["fails"]
            else ", but what it rests on fails"
            if p["ref"] in down
            else ""
        )
    )
    count = lambda l: {k: sum(p["kind"] == k for p in l) for k in KINDS}
    c, deep = count(top), count([p for p in places if p["depth"]])
    ai = sum(1 for p in places if p["asked"] and p["asked"][1] != "a person")
    lead = (
        f"{len(top)} sentences. "
        + ", ".join(f"{KINDS[k][0].lower()}: {v}" for k, v in c.items())
        + "."
        + (f" The answer goes against {', '.join(fails)}." if fails else "")
        + (f" So these lose support: {', '.join(lost)}." if lost else "")
    )
    second = (
        f"In cited papers {sum(deep.values())} more sentences: "
        + ", ".join(f"{KINDS[k][0].lower()}: {v}" for k, v in deep.items() if v)
        + ". "
        if any(deep.values())
        else "No cited paper was followed. "
    ) + (
        f"{ai} of the answered or concluded ones were certified by an AI and by no person."
        if ai
        else ""
    )
    rest = "Lean checked that every sentence has a place, that each answer from data is right for its table, and what is lost without each assumption. It didn't check that a question means what its sentence says, that the plain words match the answer, or that every assumption and every link is listed."

    def told(p):
        return p["says"] if p["kind"] in ("tested", "derived") else p["why"]

    def more(p):
        return [
            *([f"question {p['asked'][0]}, certified by {p['asked'][1]}"] if p["asked"] else []),
            *([f"assumes: {', '.join(p['assumes'])}"] if p["assumes"] else []),
            *([f"rests on: {', '.join(p['needs'])}"] if p["needs"] else []),
        ]

    md = [f"# {name}: the whole text", "", lead, second, "", rest, ""]
    if without:
        md += (
            ["## What if", ""]
            + [
                f"- **{next((w for n, w in taken if n == d), by[d]['words'] if d in by else d)}** ({'assumption ' if d not in by else ''}{d}) If this is false, {len(l)} of {'the other ' if d in by else ''}{len(places) - (d in by)} sentences lose their support: {', '.join(l) or 'none'}."
                for d, l in without
            ]
            + [
                "",
                "The others keep theirs. A sentence that loses its support isn't known to be false: nothing is left that shows it.",
                "",
            ]
        )
    md += ["## Every sentence", ""] + [
        f"{'  ' * p['depth']}- **{p['ref']}, {label(p).lower()}.** {p['words']}"
        + (f" *{told(p)}*" if told(p) else "")
        + (f" ({'; '.join(more(p))})" if more(p) else "")
        for p in places
    ]
    e = html.escape

    def row(p, deeper=True):
        under = (
            [by[r] for r in p["needs"] if r in by and by[r]["depth"] == p["depth"] + 1]
            if deeper
            else []
        )
        return (
            f"<div class='p {p['kind']}{' down' if p['ref'] in down else ''}' data-ref=\"{e(p['ref'])}\"><b>{e(p['ref'])}</b> <i>{label(p)}</i><p>{e(p['words'])}</p>"
            + (f"<p class=t>{e(told(p))}</p>" if told(p) else "")
            + (f"<small>{e('; '.join(more(p)))}</small>" if more(p) else "")
            + (
                f"<details><summary>{len(under)} in cited papers</summary>{''.join(map(row, under))}</details>"
                if under
                else ""
            )
            + "</div>"
        )

    options = "".join(
        f'<option value="{e(json.dumps([d if d in by else None, l]))}">{e(next((w for n, w in taken if n == d), by[d]["words"] if d in by else d))}</option>'
        for d, l in without
    )
    page = (
        f"""<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport content="width=device-width"><title>{e(name)}: the whole text</title><style>
:root{{color-scheme:light dark}}body{{font:16px/1.5 system-ui,sans-serif;max-width:46rem;margin:2rem auto;padding:0 1rem}}h1{{font-size:1.4rem}}.p{{border-left:4px solid #8888;padding:.1rem .8rem;margin:.8rem 0}}.p p{{margin:.2rem 0}}.p i{{opacity:.75;font-size:.85rem}}
.t{{font-weight:600}}.tested{{border-color:#2a8a4a}}.derived{{border-color:#7a4fb0}}.follows{{border-color:#3a6fc4}}.printed{{border-color:#c08a1e}}.cannot{{border-color:#b04a3a}}.p.down{{border-color:#b3261e}}.down>i{{color:#b3261e;opacity:1}}.lost{{opacity:.55}}.lost>p:first-of-type{{}}.lost>b::after{{content:" loses its support"}}.false{{border-color:#b3261e}}.false>b::after{{content:" taken as false"}}small{{opacity:.75}}
select{{font:inherit;max-width:100%;padding:.3rem}}</style><h1>{e(name)}: the whole text</h1><p><b>{e(lead)}</b> {e(second)}</p><p><small>{e(rest)}</small></p>"""
        + (
            f"<p><label>What if this were false?<br><select id=w><option value='[null,[]]'>Everything holds</option>{options}</select></label></p><p id=c aria-live=polite></p>"
            if without
            else ""
        )
        + "".join(map(row, top))
        + """<script>const w=document.getElementById('w');if(w)w.onchange=()=>{const [f,l]=JSON.parse(w.value),s=new Set(l);document.querySelectorAll('.p').forEach(p=>{p.classList.toggle('lost',s.has(p.dataset.ref));p.classList.toggle('false',p.dataset.ref===f)});
document.getElementById('c').textContent=w.selectedIndex?(f?f+' is taken as false. ':'')+(l.length?(l.length===1?'1'+(f?' other':'')+' sentence loses its support':l.length+(f?' other':'')+' sentences lose their support')+': '+l.join(', ')+'. That doesn’t make them false: nothing is left that shows them.':'No '+(f?'other ':'')+'sentence loses its support.'):''}</script></html>"""
    )
    return "\n".join(md) + "\n", page
