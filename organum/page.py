"""One page for a person to read before anything is published: what is claimed, how it was tested, what it rests on, and
which words a claim defines for itself, since a true proof can still mislead there. Made from the last check only."""

import html
import json

from . import challenges as chal
from . import claims as cl
from .project import Problem, short, write

STYLE = """body{font:16px/1.55 system-ui,sans-serif;max-width:46rem;margin:2rem auto;padding:0 1rem;color:#1b1b1b;background:#fff}
h1{font-size:1.6rem}h2{font-size:1.2rem;margin-top:2.2rem;border-bottom:1px solid #ccc}article{margin:1rem 0}p{margin:.25rem 0}
.small{color:#555;font-size:.9rem;overflow-wrap:anywhere}.warn{color:#a33000;font-weight:600}
pre{background:#f4f4f4;padding:.6rem;overflow-x:auto;font-size:.85rem;white-space:pre-wrap}
@media(prefers-color-scheme:dark){body{color:#e6e6e6;background:#181818}.small{color:#aaa}.warn{color:#ff9d70}pre{background:#262626}}"""
e = lambda s: html.escape(str(s))
p_ = lambda s, c="": f'<p class="{c}">{e(s)}</p>' if s else ""
lean = lambda s, what="In Lean": (
    f"<details><summary>{e(what)}</summary><pre>{e(s)}</pre></details>" if s else ""
)


def when(v):
    """What shows that a version is as old as it says."""
    g = v["git"]
    if not g:
        return "Not in Git yet, so only this machine says when it was frozen."
    return f"In Git since {g['when'][:10]}, commit {g['commit']}" + (
        "." if g["pushed"] else ", not pushed yet."
    )


def stated(s, depth, words):
    out = [f'<article style="margin-left:{depth * 1.2}rem">', f"<p><b>{e(s['says'])}</b></p>"]
    bad = s["kind"] == "unclear" or not s["versions"] and s["answers"]
    out.append(
        p_(f"{s['name']}: {cl.status(s)}", "warn" if s["kind"] != "words" and bad else "small")
    )
    if s["supports"]:
        out.append(p_(cl.step(s), "small" if s["link"] or s["because"] else "warn"))
    out.append(
        p_(s["leaves_out"] and f"Leaves out: {s['leaves_out']}", "small")
        + p_(s["test"] and f"Test: {s['test']}", "small")
    )
    for v in s["versions"]:
        out.append(
            p_(
                f"Version {v['version']}, {v['frozen'][:10]}, results {v['results']}. {v['note'] and v['note'].rstrip('.') + '. '}{when(v)}",
                "small",
            )
        )
        if v is not s["versions"][-1]:
            out.append(p_(f"It said: {v['says']}", "small"))
    out.append(lean("\n\n".join(words[n]["lean"] for n in s.get("defined", []) if n in words)))
    return "\n".join([*out, "</article>"])


def make(p, files):
    if not p.last_check.is_file():
        raise Problem("nothing has been checked yet, or the last check failed: run `organum check`")
    c = json.loads(p.last_check.read_text(encoding="utf-8"))
    if c["files"] != files:
        raise Problem("files changed since the last check: run `organum check`")
    for s in c["stated"]:
        s["versions"] = cl.versions(p, s["name"])  # committed or pushed since, perhaps
    words, records = {w["name"]: w for w in c["words"]}, {r["name"]: r for r in c["records"]}
    names = lambda ns: ", ".join(map(short, ns))
    out = [
        f"<h1>{e(p.name)}: read before publishing</h1>",
        p_(
            f"By {p.who}. Lean checked every proof here. It can't check that the words mean what you want, "
            "or that a record is true. Those are yours to read."
        ),
    ]
    if not c["passed"]:
        out.append(p_("The last check found software that does not follow its definition.", "warn"))
    for r, why in c.get("fallen", {}).items():
        out.append(p_(f"A claim rests on {short(r)}, which no longer stands: {why}", "warn"))
    for r, at in c.get("gone", {}).items():
        out.append(
            p_(
                f"The source of {short(r)} is gone: {at} doesn't publish it any more. The copy here is signed, so it still counts.",
                "small",
            )
        )
    for r in c["retracted"]:
        out.append(p_(f"A claim rests on {r}, which was retracted.", "warn"))
    for head, items in cl.sections(c["stated"]):
        out += [f"<h2>{e(head)}</h2>", *(stated(s, d, words) for d, s in items)]
    if c["challenges"]:
        out.append("<h2>Challenges, and what answers them</h2>")
        for q in c["challenges"]:
            out.append(
                f"<article><p><b>{e(q['says'])}</b></p>{p_(p.label(q['name']), 'small')}{p_(q['certified'][0].upper() + q['certified'][1:] + '.', 'warn' if q['doubt'] else 'small')}{''.join(p_(l.removeprefix('! ') + '.', 'warn' if l.startswith('! ') else 'small') for l in chal.of(q))}"
                + (
                    "".join(
                        p_(f"{n.rsplit('.', 1)[-1]} no longer counts as an answer: {no}", "warn")
                        if (no := q.get("fallen", {}).get(n))
                        else p_(f"Answered by {n.rsplit('.', 1)[-1]}: {q['said'][n]}", "small")
                        for n in q["answers"]
                    )
                    or p_("No answer yet.", "small")
                )
                + p_(
                    q["corrected"]
                    and f"Corrected since it was certified: {names(q['corrected'])}.",
                    "small",
                )
                + lean(words.get(q["name"], {}).get("lean"))
                + "</article>"
            )
    if c["sentences"]:
        out.append("<h2>Sentences of the paper, and the claims behind them</h2>")
        for s in c["sentences"]:
            out.append(
                f"<article>{p_(s['text'])}{p_('Rests on ' + names(s['claims']), 'small')}"
                + (
                    p_("Known difference: the paper says something else.", "warn")
                    if s["known_difference"]
                    else ""
                )
                + "</article>"
            )
    out.append("<h2>Everything proved</h2>")
    for t in c["claims"]:
        ran = [r for r in t["records"] if records.get(r, {}).get("ran")]
        rests = (
            f"Rests on the records {names(t['records'])}."
            + (
                f" {names(ran)}: a program's run, and Lean didn't check what the program did."
                if ran
                else ""
            )
            if t["records"]
            else (
                "Rests on no record, though it has figures or text typed in. No source is kept for them."
                if t["typed"]
                else "Rests on no record: mathematics, not a finding about the world."
            )
        )
        out.append(
            f"<article>{p_(t['doc'] or t['name'])}{p_(p.label(t['name']), 'small')}{p_(rests, 'warn' if t['typed'] else 'small')}"
            f"{p_(t['words'] and 'Uses the words ' + names(t['words']) + '.', 'small')}{lean(t['says'])}</article>"
        )
    used = {w for t in c["claims"] for w in t["words"]}
    if used & set(words):
        out += [
            "<h2>Words these claims define for themselves</h2>",
            p_("Check that each means what you would expect from its name.", "small"),
        ]
        out += [
            f"<article><p><b>{e(n.rsplit('.', 1)[-1])}</b>: {e(w['doc'])}</p>{lean(w['lean'])}</article>"
            for n, w in words.items()
            if n in used
        ]
    out.append("<h2>Records</h2>")
    out += [
        f"<article><p><b>{e(n.rsplit('.', 1)[-1])}</b>: {e(r['doc'])}</p>{p_(r['id'], 'small')}"
        f"{p_((r['compared'][0].upper() + r['compared'][1:] if r['compared'] else 'Nobody has said yet that they compared it with its source') + '.', 'small')}</article>"
        for n, r in records.items()
    ]
    if c["retractions"]:
        out += [
            "<h2>Retracted</h2>",
            p_("Earlier data that turned out wrong.", "small"),
            *(p_(r) for r in c["retractions"]),
        ]
    f = p.root / ".organum" / "page.html"
    write(
        f,
        f'<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>{e(p.name)}</title><style>{STYLE}</style>\n'
        + "\n".join(filter(None, out))
        + "\n</html>\n",
    )
    return f
