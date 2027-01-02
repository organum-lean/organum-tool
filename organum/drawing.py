"""An answer as a page for a browser, and a statement as a card for a chat. What they show comes from answers.py and show.py; this only draws it.
The page is .organum/answer.html: one file, no server, nothing from the internet."""

import html
import os
import re
import urllib.parse
import webbrowser

from . import answers
from .project import HERE, Problem, write

e = lambda s: html.escape(str(s))
LINK = re.compile(r"\[((?:[^\[\]]|\[[^\[\]]*\])*)\]\((https://organum\.invalid/[^\s()]*)\)")
LOST = re.compile(r"\(✗ [^`()]*: `[^`]*`\)")  # how show.py marks a link to a name it doesn't find
MARKS = {"good": "✓", "bad": "✗", "doubt": "!", "none": "▪"}
ROWS = 8  # how many rows of a table stand on the page


def para(text, kind=""):
    return f'<p class="{kind}">{e(text)}</p>' if kind else f"<p>{e(text)}</p>"


def more(title, inner):
    return f"<details><summary>{e(title)}</summary>{inner}</details>"


def table(head, rows, cell=e):
    line = lambda tag, xs: f"<tr>{''.join(f'<{tag}>{cell(x)}</{tag}>' for x in xs)}</tr>"
    return f'<div class="wide"><table>{line("th", head)}{"".join(line("td", r) for r in rows)}</table></div>'


# ---------------------------------------------------------------- what stands beside the answer


def leads(s):
    """A source as a link to a web page or to a file of the project. Anything else stays words."""
    words = e(s["words"])
    if "url" in s:
        return f'<a href="{e(s["url"])}" target="_blank" rel="noreferrer">{words}</a>'
    if "file" in s:
        at = f"#page={e(s['page'])}" if s["page"] else ""
        return f'<a href="../{e(urllib.parse.quote(s["file"]))}{at}" target="_blank">{words}</a>'
    return words


def record(r):
    bad, mark, rows = r["bad"], r["marked"], r["rows"]
    out = [para(f"{'✗' if bad else '▪'} {r['title']}", "name"), para(r["about"])]
    if mark:
        out.append(
            para(f"Marked as wrong by {mark['by']}, {mark['when']}: {mark['reason']}", "red")
        )
        if mark["replacement"]:
            out.append(para(f"Replaced by {mark['replacement']}"))
    if r["falls"]:
        items = "".join(f"<li>{e(t)}</li>" for t in r["falls"])
        out.append(para("What falls with it", "red") + f"<ul>{items}</ul>")
    out += [f'<p class="from">{leads(s)}</p>' for s in r["sources"] or []]
    if r["sources"] == []:
        out.append(para("No source is given", "amber"))
    out += [para(t, "amber" if doubt else "dim") for t, doubt in r["compared"]]
    if r["unseen"]:
        out.append(para("Nobody looked at it before it was entered", "amber"))
    out += [para(f"Not known: {u}", "amber") for u in r["unknown"]]
    if rows:
        every = leads({"words": "All rows", "file": r["file"], "page": ""})
        out.append(
            more(f"{len(rows) - 1} rows", table(rows[0], rows[1 : ROWS + 1]) + f"<p>{every}</p>")
        )
    out.append(more("How it came in, in full", para(r["says"])))
    return f'<div class="card{" bad" * bad}">{"".join(out)}</div>'


def bars(found, holds):
    if not found:
        return ""
    bar = lambda who, track, says: (
        f'<div class="bar{" scale" * (not says)}"><span class="who">{e(who)}</span>'
        f'<span class="track">{track}</span><b>{says}</b></div>'
    )
    out = [
        bar(
            n,
            f'<i style="left:{a / 10}%;width:{max(b - a, 4) / 10}%"></i>',
            answers.told(a, b),
        )
        for n, a, b in found
    ]
    return f'<div class="bars{" off" * (not holds)}">{"".join(out)}{bar("", "<s>0%</s><s>50%</s><s>100%</s>", "")}</div>'


def panel(i, v):
    kind, certified = v["kind"], v["certified"]
    out = [
        "<h2>Organum</h2><h3>The answer says</h3>",
        para(v["sentence"], "said"),
        para(f"{MARKS[kind]} {v['head']}", f"state {kind}"),
        bars(v["ranges"], v["holds"]),
    ]
    if (found := v["assumes"]) is not None:
        out.append(f"<h3>{'It holds only' if found else 'What it assumes'}</h3>")
        where = lambda n: f'<span class="dim"> (definition {e(n)})</span>' if n else ""
        out += [f'<p class="if"><b>IF</b>{e(t[2:])}{where(n)}</p>' for n, t in found]
        if not found:
            out.append(para("No IF is written in the question or its definitions", "dim"))
    if v["typed"]:
        out.append(para(f"Typed into it, and in no record: {', '.join(v['typed'])}", "amber"))
    if v["kind"] != "none" or v["records"]:
        cards = "".join(record(r) for r in v["records"]) or para("It rests on no record")
        out.append(f'<h3>It rests on</h3><div class="tree">{cards}</div>')
    out.append(f"<h3>{'What was asked' if v['asked'] else 'In words'}</h3>{para(v['says'])}")
    out += [para(t, "amber" if doubt else "dim") for t, doubt in certified]
    if v["lean"]:
        out.append(more("In Lean", f"<pre>{e((chr(10) * 2).join(v['lean']))}</pre>"))
    lines = "".join(
        f"<h4>{e(t)}</h4>" if m == "#" else para(f"{m} {t}", "amber" * doubt)
        for m, t, doubt in v["lines"]
    )
    out.append(more("Everything Organum says about it", lines))
    return f'<section id="s{i}" class="panel">{"".join(out)}</section>'


# ---------------------------------------------------------------- the answer


def inline(text, place):
    """One piece of text: links that were confirmed, other links, bold, italics and code."""

    def plain(s):
        s = e(s)
        s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
        s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
        s = re.sub(r"(?<![\w*])\*([^*\s][^*]*)\*(?![\w*])", r"<i>\1</i>", s)
        return re.sub(
            r"\[([^\[\]]+)\]\((https://[^\s()&]+)\)",
            r'<a href="\2" target="_blank" rel="noreferrer">\1</a>',
            s,
        )

    parts, at = [], 0
    for m in LINK.finditer(text):
        if m[2] not in place:
            continue
        i, kind = place[m[2]]
        parts.append(plain(text[at : m.start()]))
        parts.append(f'<a class="claim {kind}" href="#s{i}" data-to="s{i}">{plain(m[1])}</a>')
        at = m.end()
    return "".join(parts) + plain(text[at:])


def prose(text, place):
    """The small part of Markdown that answers use. Everything else stays as it was written."""
    item, rule = re.compile(r"\s*([-*]|\d+\.) (.*)"), re.compile(r"[\s|:-]*-[\s|:-]*")
    begins = re.compile(r"#{1,4} |```|\s*([-*]|\d+\.) ")
    cells = lambda l: [c.strip() for c in re.split(r"(?<!\\)\|", l.strip().strip("|"))]
    go = lambda s: inline(s, place)
    out, lines, i = [], text.splitlines(), 0

    def until(stop, start):
        return next((j for j in range(start, len(lines)) if stop(lines[j])), len(lines))

    while i < len(lines):
        l = lines[i]
        if not l.strip():
            i += 1
        elif l.startswith("```"):
            end = until(lambda x: x.startswith("```"), i + 1)
            out.append(f"<pre>{e(chr(10).join(lines[i + 1 : end]))}</pre>")
            i = end + 1
        elif m := re.match(r"#{1,4} (.*)", l):
            out.append(f"<h3>{go(m[1])}</h3>")
            i += 1
        elif "|" in l and i + 1 < len(lines) and rule.fullmatch(lines[i + 1]):
            end = until(lambda x: "|" not in x, i + 2)
            out.append(table(cells(l), map(cells, lines[i + 2 : end]), go))
            i = end
        elif m := item.match(l):
            end = until(lambda x: not item.match(x), i)
            tag = "ul" if m[1] in "-*" else "ol"
            items = "".join(f"<li>{go(item.match(x)[2])}</li>" for x in lines[i:end])
            out.append(f"<{tag}>{items}</{tag}>")
            i = end
        else:
            end = until(lambda x: not x.strip() or begins.match(x), i + 1)
            out.append(f"<p>{go(' '.join(lines[i:end]))}</p>")
            i = end
    return "\n".join(out)


def page(p, found):
    """The page, as text."""
    links = found["links"]
    place = {to: (i, v["kind"]) for i, (to, v) in enumerate(links.items(), 1)}
    wrong = dict.fromkeys(
        r["title"].split(",")[0] for v in links.values() for r in v["records"] if r["bad"]
    )
    falls = sum(v["state"] == "retracted" for v in links.values())
    band = (
        f'<p class="band"><b>✗ Marked as wrong: {e(", ".join(wrong))}.</b> {falls} of the {len(links)} linked statements below no longer count{"s" * (falls == 1)}.</p>'
        if wrong
        else ""
    )
    nothing = "Nothing in this answer is linked to a statement, so nothing in it was checked."
    parts = {
        "title": e(p.name),
        "band": band,
        "answer": prose(found["text"], place),
        "panels": "".join(panel(i, v) for i, v in enumerate(links.values(), 1))
        or f'<section class="panel"><h2>Organum</h2>{para(nothing)}</section>',
    }
    frame = (HERE / "answer.html").read_text(encoding="utf-8")
    return re.sub(r"\{\{(\w+)\}\}", lambda m: parts[m[1]], frame)


def shown(p, text=None):
    """Draw an answer, keep its text for the next time, and open the page. Gives what to tell whoever asked. Without `text`, the last answer is drawn as things stand now."""
    kept, f = p.root / ".organum" / "answer.md", p.root / ".organum" / "answer.html"
    if text is None:
        if not kept.is_file():
            raise Problem("no answer was shown yet")
        text = kept.read_text(encoding="utf-8")
    found = answers.of(p, text)
    write(f, page(p, found))
    write(kept, text)
    if os.environ.get("ORGANUM_VIEW") != "closed":
        if os.name == "nt":
            os.startfile(f)
        else:
            webbrowser.open(f.as_uri())
    said = [f"{v['name']}: {v['words'] or v['kind']}" for v in found["links"].values()]
    said += [f"no link: {l}" for l in LOST.findall(found["text"])]
    nothing = "No sentence is linked to a statement, so nothing in it was checked"
    return "\n".join([f"Shown in the person's browser ({f.name}).", *(said or [nothing])])


# ---------------------------------------------------------------- a card for a chat

KINDS = {"challenge": "Question", "claim": "Statement", "record": "Record", "word": "Definition"}
COLOURS = {"✓": "success", "✗": "danger", "!": "warning"}
CARD = """<style>
.card{background:var(--surface-1);border:1px solid var(--border);border-radius:10px;padding:14px 16px;margin:0 0 12px;color:var(--text-primary);font-size:14px;line-height:1.45}
.card p{margin:4px 0;overflow-wrap:anywhere}.card .says{font-size:16px;font-weight:600;margin:2px 0 8px}.card .dim,.card summary,.card h4{color:var(--text-secondary)}
.card .success{color:var(--text-success)}.card .warning{color:var(--text-warning)}.card .danger{color:var(--text-danger)}
.card h4{font-size:13px;margin:12px 0 2px}.card summary{cursor:pointer;font-size:13px;margin-top:10px}.card pre{white-space:pre-wrap;overflow-wrap:anywhere;font-size:12.5px;margin:6px 0 0}
</style>"""


def card(v):
    """One statement. Its records stand open, and the rest is one press away."""

    def line(mark, text, doubt):
        colour = COLOURS.get(mark) or ("warning" if doubt else "" if mark else "dim")
        return para(f"{mark} {text}".strip(), colour)

    parts = [["", []]]
    for m, t, doubt in v["lines"]:
        if m == "#":
            parts.append([t, []])
        else:
            parts[-1][1].append((m, t, doubt))
    lean = v["lean"] if v["kind"] == "word" else ""
    first = [l for l in parts[0][1] if not (lean and l[1].startswith(("In Lean:", "  ")))]
    out = [para(f"{KINDS[v['kind']]} · {v['name']}", "dim")]
    out += [para(v["says"] or v["words"], "says"), *(line(*l) for l in first)]
    for title, lines in parts[1:]:
        body = "".join(line(*l) for l in lines)
        stands_open = title == "Records it rests on" or not lines
        out.append(f"<h4>{e(title)}</h4>{body}" if stands_open else more(title, body))
    if lean:
        out.append(more("In Lean", f"<pre>{e(lean)}</pre>"))
    return f'<div class="card">{"".join(out)}</div>'


def cards(views):
    """HTML without a page around it, in the colours of the chat it stands in. No script, no link, nothing from the internet."""
    return CARD + "".join(card(v) for v in views)
