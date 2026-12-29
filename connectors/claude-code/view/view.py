"""An answer as a page: each sentence that Organum confirms, its range, what it assumes, and the records it rests on, with links to where they came from.

    python view.py PROJECT ANSWER.md      draw that answer and open it in the browser
    python view.py PROJECT                draw the last one again, as things stand now
    python view.py PROJECT serve          one tool for an AI app (MCP over stdin and stdout): show_answer

It decides nothing. Whether a sentence holds, and in which words, is what `organum show` says. The rest is copied from the project's own files.
The page is .organum/answer.html: one file, no server, nothing from the internet. Standard library only (Python 3.11 or later), with `organum` on the path."""
import csv, hashlib, html, io, json, os, re, shutil, subprocess, sys, tomllib, urllib.parse, webbrowser
from pathlib import Path

ADDRESS = re.compile(r"\[((?:[^\[\]]|\[[^\[\]]*\])*)\]\((https://organum\.invalid/[^\s()]*)\)")
GONE = re.compile(r"\w+, (retracted|no longer stands)")
e = lambda s: html.escape(str(s))
flat = lambda s: " ".join(str(s).split())
short = lambda n: n.rsplit(".", 1)[-1]

# A range is drawn only for these two definitions, letter for letter: the ends are thousandths. Anything else is shown as Lean has it.
RANGES = {"Exact95": "873be70be7bbc28f", "ComparedFairly": "53afe75a35a03992"}


def organum(p, *args, say=""):
    r = subprocess.run([shutil.which("organum") or "organum", *args], cwd=p, input=say, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=1800)
    return r.returncode, r.stdout, r.stderr


def asked(p, *args, say=""):
    code, out, err = organum(p, "show", *args, say=say)
    if code: raise ValueError((err or out).strip()[-600:])
    return json.loads(out)


def read(f, otherwise):
    try: return json.loads(f.read_text(encoding="utf-8"))
    except (OSError, ValueError): return otherwise


# --- what the project's files say about a record ---------------------------------------------------------------------

def addresses(p):
    """For each fingerprint, the web address it was opened at, if a door wrote that down."""
    f, out = p / "trace" / "trace.jsonl", {}
    for l in f.read_text(encoding="utf-8").splitlines() if f.is_file() else []:
        s = json.loads(l)
        if s.get("door") in ("open", "shape"): out.setdefault(s["got"], s["asked"])
    return out


def link(p, to, words, page=""):
    """A link to a web page or to a file of the project. Anything else stays words."""
    if to.startswith("https://"): return f'<a href="{e(to)}" target="_blank" rel="noreferrer">{e(words)}</a>'
    f = (p / to).resolve()
    if not f.is_relative_to(p) or not f.is_file(): return e(words)
    return f'<a href="../{e(urllib.parse.quote(f.relative_to(p).as_posix()))}{page}" target="_blank">{e(words)}</a>'


def record(p, name, view, toml, marks, web, claims):
    """One record: what it is, where it came from, and where in the original each value stands."""
    r = next((r for r in toml.get("records", []) if r.get("name") == name), {})
    now = next((t for _, t, d in view["lines"] if d and t.startswith(name + ",")), "")          # what the tool says is the matter with it
    bad = bool(GONE.fullmatch(now))
    wrong = next((m for m in reversed(marks) if m["record"].split("@")[0] == name), None) if bad else None
    out = [f'<div class="card{" bad" if bad else ""}"><p class="name">{"✗" if bad else "▪"} {e(now or name)}</p><p>{e(r.get("about") or flat(view["says"]))}</p>']
    if bad:
        if wrong: out.append(f'<p class="red">Marked as wrong by {e(wrong.get("by") or "its maker")}, {e(wrong["when"][:10])}: {e(wrong["reason"])}</p>')
        if wrong and wrong.get("replacement"): out.append(f'<p>Replaced by {e(wrong["replacement"])}</p>')
        fell, on = [], False
        for m, t, d in view["lines"]:
            if m == "#": on = t.startswith("Also resting on")
            elif on and d: fell.append(next((f"{n}: {flat(c['doc'])}" for n, c in claims.items() if n + ": " in t), t))
        if fell: out.append('<p class="red">What falls with it</p><ul>' + "".join(f"<li>{e(t)}</li>" for t in fell) + "</ul>")
    data, rows = p / r.get("file", "-"), []
    if data.is_file() and data.suffix == ".csv": rows = list(csv.reader(io.StringIO(data.read_text(encoding="utf-8-sig"))))
    files = [*r.get("originals", []), *(f for f, _ in r.get("run", {}).get("inputs", []) if f.startswith("data/originals/"))]
    seen, links = {}, []
    if r.get("detail"): links.append(e(r["detail"]))
    if r.get("fetched_from"): links.append(link(p, r["fetched_from"], r["fetched_from"]))
    for f in files:
        got = hashlib.sha256((p / f).read_bytes()).hexdigest() if (p / f).is_file() else ""
        if got in web: links.append(link(p, web[got], web[got]))
        links.append(link(p, f, "the copy that was saved" if f.startswith("data/originals/") else f))
    if rows and "found_in" in rows[0]:
        i = rows[0].index("found_in")
        for x in rows[1:]: seen.setdefault(x[i], 0); seen[x[i]] += 1
        pdf = next((f for f in files if f.lower().endswith(".pdf")), None)
        for place, n in list(seen.items())[:8]:
            at = re.match(r"(?:p\.|page)\s*(\d+)", place, re.I)
            links.append((link(p, pdf, place, f"#page={at[1]}") if pdf and at else e(place)) + f" ({n} value{'s' * (n > 1)})")
        if len(seen) > 8: links.append(f"and {len(seen) - 8} more places")
    out.append("".join(f'<p class="from">{l}</p>' for l in links) or '<p class="amber">No source is given</p>')
    out += [f'<p class="{"amber" if d else "dim"}">{e(t)}</p>' for m, t, d in view["lines"] if m == "" and "ompared with its source" in t]
    if r.get("unseen"): out.append('<p class="amber">Nobody looked at it before it was entered</p>')
    out += [f'<p class="amber">Not known: {e(u)}</p>' for u in r.get("unknown", [])]
    if rows:
        out.append(f'<details><summary>{len(rows) - 1} rows</summary><div class="wide"><table><tr>{"".join(f"<th>{e(c)}</th>" for c in rows[0])}</tr>' +
                   "".join(f'<tr>{"".join(f"<td>{e(c)}</td>" for c in x)}</tr>' for x in rows[1:9]) + f'</table></div><p>{link(p, r["file"], "All rows")}</p></details>')
    out.append(f'<details><summary>How it came in, in full</summary><p>{e(flat(view["says"]))}</p></details></div>')
    return "".join(out)


# --- one statement ---------------------------------------------------------------------------------------------------

def known(words, name):
    """Whether the project's definition of this name is the very one that this page can draw."""
    w = next((w for n, w in words.items() if short(n) == name), None)
    return bool(w) and hashlib.sha256(flat(w["lean"]).encode()).hexdigest()[:16] == RANGES[name]


def ranges(lean, uses, words):
    """The ranges in an answer, with their names if it gives any. Empty if they aren't of a kind this page knows."""
    here = {n: w for n, w in words.items() if n in uses}
    if known(here, "Exact95") and (m := re.fullmatch(r"[\w.]+ \((\d+), (\d+)\)", lean)): return [("", int(m[1]), int(m[2]))]
    if known(here, "Exact95") and known(here, "ComparedFairly"): return [(n, int(a), int(b)) for n, a, b in re.findall(r"(\w+) := \((\d+), (\d+)\)", lean)]
    return []


def bars(found, holds):
    if not found: return ""
    out = [f'<div class="bars{"" if holds else " off"}">']
    for n, a, b in found:
        out.append(f'<div class="bar"><span class="who">{e(n)}</span><span class="track"><i style="left:{a / 10}%;width:{max(b - a, 4) / 10}%"></i></span><b>{a / 10:.1f}% to {b / 10:.1f}%</b></div>')
    return "".join(out) + '<div class="bar scale"><span class="who"></span><span class="track"><s>0%</s><s>50%</s><s>100%</s></span><b></b></div></div>'


def ifs(question, uses, words):
    """Every sentence with an IF that stands in the question or in a definition it uses."""
    texts = [("", question), *((short(n), words[n]["doc"]) for n in uses if n in words)]
    return [(n, m[0]) for n, t in texts for m in re.finditer(r"\bIF\b[^.]*\.?", flat(t))]


def panel(p, i, v, last, drawn):
    words = {w["name"]: w for w in [*last.get("words", []), *last.get("others", [])]}
    asks = last.get("challenges", [])
    is_ = lambda n: n == v["name"] or n.endswith("." + v["name"])
    q = next((c for c in asks if is_(c["name"]) or any(is_(a) for a in c["answers"] + list(c.get("fallen", {})))), None)
    uses = (q or next((c for c in last["claims"] if is_(c["name"])), {})).get("words", [])
    kind = "good" if v["holds"] else "none" if v["kind"] != "claim" else "bad" if v["state"] in ("refuted", "retracted", "absent") else "doubt"
    head = {"challenge": "A question, not an answer", "record": "A record", "word": "A definition"}.get(v["kind"], v["words"])
    out = [f'<section id="s{i}" class="panel"><h2>Organum</h2><h3>The answer says</h3><p class="said">{e(v["sentence"])}</p>',
           f'<p class="state {kind}">{ {"good": "✓", "bad": "✗", "doubt": "!", "none": "▪"}[kind]} {e(head)}</p>', bars(ranges(v["lean"], uses, words), v["holds"])]
    rests, on = [], False
    for m, t, d in v["lines"]:
        if m == "#": on = t.startswith("Records it rests on"); none = t if t.startswith("It rests on no record") else ""; rests += [("", none)] if none else []
        elif on and m: rests.append((t.split(",")[0], t))
    if v["kind"] == "record": rests = [(short(v["name"]), "")]
    if v["kind"] in ("claim", "challenge"):
        found = ifs(v["says"], uses, words)
        out.append("<h3>It holds only</h3>" if found else "<h3>What it assumes</h3>")
        out += [f'<p class="if"><b>IF</b>{e(t[2:])}{f"<span class=dim> (definition {e(n)})</span>" if n else ""}</p>' for n, t in found] or ['<p class="dim">No IF is written in the question or its definitions</p>']
    if rests: out.append(f"<h3>{'The record' if v['kind'] == 'record' else 'It rests on'}</h3>" + '<div class="tree">' + "".join(drawn[n] if n in drawn else f"<p>{e(t)}</p>" for n, t in rests) + "</div>")
    out.append(f'<h3>{"What was asked" if q else "In words"}</h3><p>{e(flat(v["says"]))}</p>')
    out += [f'<p class="{"amber" if d else "dim"}">{e(t)}</p>' for m, t, d in v["lines"] if t.startswith(("Certified", "Not certified", "Changed since"))]
    lean = [v["lean"]] * bool(v["lean"]) + [words[n]["lean"] for n in ([q["name"]] if q else []) + list(uses) if n in words and not (q and n == q["name"] and n in uses)]
    if lean: out.append(f'<details><summary>In Lean</summary><pre>{e(chr(10).join(x + chr(10) for x in lean))}</pre></details>')
    others = [(m, t, d) for m, t, d in v["lines"]]
    out.append('<details><summary>Everything Organum says about it</summary>' + "".join(f"<h4>{e(t)}</h4>" if m == "#" else f'<p class="{"amber" if d else ""}">{e(m)} {e(t)}</p>' for m, t, d in others) + "</details></section>")
    return "".join(out), kind


# --- the answer ------------------------------------------------------------------------------------------------------

def inline(p, t, place):
    """One piece of text: links that Organum confirmed, other links, bold, italics and code."""
    parts, at = [], 0
    def plain(s):
        s = e(s)
        s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
        s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
        s = re.sub(r"(?<![\w*])\*([^*\s][^*]*)\*(?![\w*])", r"<i>\1</i>", s)
        return re.sub(r"\[([^\[\]]+)\]\((https://[^\s()&]+)\)", r'<a href="\2" target="_blank" rel="noreferrer">\1</a>', s)
    for m in ADDRESS.finditer(t):
        if m[2] not in place: continue
        i, kind = place[m[2]]
        parts += [plain(t[at:m.start()]), f'<a class="claim {kind}" href="#s{i}" data-to="s{i}">{plain(m[1])}</a>']; at = m.end()
    return "".join(parts) + plain(t[at:])


def prose(p, text, place):
    """The small part of Markdown that answers use. Everything else stays as it was written."""
    out, lines, i = [], text.splitlines(), 0
    cells = lambda l: [c.strip() for c in re.split(r"(?<!\\)\|", l.strip().strip("|"))]
    go = lambda s: inline(p, s, place)
    while i < len(lines):
        l = lines[i]
        if not l.strip(): i += 1
        elif l.startswith("```"):
            j = next((j for j in range(i + 1, len(lines)) if lines[j].startswith("```")), len(lines))
            out.append(f"<pre>{e(chr(10).join(lines[i + 1:j]))}</pre>"); i = j + 1
        elif m := re.match(r"(#{1,4}) (.*)", l): out.append(f"<h3>{go(m[2])}</h3>"); i += 1
        elif "|" in l and i + 1 < len(lines) and re.fullmatch(r"[\s|:-]*-[\s|:-]*", lines[i + 1]):
            out.append(f'<div class="wide"><table><tr>{"".join(f"<th>{go(c)}</th>" for c in cells(l))}</tr>'); i += 2
            while i < len(lines) and "|" in lines[i]: out.append(f'<tr>{"".join(f"<td>{go(c)}</td>" for c in cells(lines[i]))}</tr>'); i += 1
            out.append("</table></div>")
        elif m := re.match(r"\s*([-*]|\d+\.) ", l):
            tag = "ul" if m[1] in "-*" else "ol"; out.append(f"<{tag}>")
            while i < len(lines) and (m := re.match(r"\s*([-*]|\d+\.) (.*)", lines[i])): out.append(f"<li>{go(m[2])}</li>"); i += 1
            out.append(f"</{tag}>")
        else:
            j = i
            while j < len(lines) and lines[j].strip() and not re.match(r"#{1,4} |```|\s*([-*]|\d+\.) ", lines[j]): j += 1
            j = max(j, i + 1); out.append(f"<p>{go(' '.join(lines[i:j]))}</p>"); i = j
    return "\n".join(out)


def draw(p, text):
    """Check the links, collect what each statement rests on, and write the page."""
    try: got = asked(p, "--text", say=text)
    except ValueError: got = None
    if not got or any(v["state"] == "outOfDate" for v in got["links"].values()):
        code, out, err = organum(p, "check")                     # as things stand now, not as they were
        got = asked(p, "--text", say=text)
    last, toml = read(p / ".organum" / "last.json", {}), tomllib.loads((p / "organum.toml").read_text(encoding="utf-8"))
    marks, web = [read(f, {}) for f in sorted((p / "retractions").glob("*.json"))], addresses(p)
    names = [short(r["name"]) for r in last.get("records", [])]
    names = [n for n in names if names.count(n) == 1]                  # two with one name: only the tool's own line is shown
    claims = {c["name"].removeprefix(f"Organum.{toml.get('name')}."): {**c, "doc": next((q["says"] for q in last.get("challenges", []) if c["name"] in [*q["answers"], *q.get("fallen", {})]), c["doc"])} for c in last.get("claims", [])}
    drawn = {n: record(p, n, v, toml, [m for m in marks if m.get("record")], web, claims) for n, v in zip(names, asked(p, *names, "--json"))} if names else {}
    place, panels = {}, []
    for i, (to, v) in enumerate(got["links"].items(), 1):
        h, kind = panel(p, i, v, last, drawn)
        place[to] = i, kind; panels.append(h)
    # what is marked wrong and touches this answer
    wrong = {t.split(",")[0]: None for v in got["links"].values() for m, t, d in v["lines"] if d and GONE.fullmatch(t)}
    falls = sum(v["state"] == "retracted" for v in got["links"].values())
    band = f'<p class="band"><b>✗ Marked as wrong: {e(", ".join(wrong))}.</b> {falls} of the {len(place)} linked statements below no longer count{"s" * (falls == 1)}.</p>' if wrong else ""
    page = PAGE.replace("{{title}}", e(toml.get("name", p.name))).replace("{{band}}", band).replace("{{answer}}", prose(p, got["text"], place)).replace("{{panels}}", "".join(panels) or '<section class="panel"><h2>Organum</h2><p>Nothing in this answer is linked to a statement, so nothing in it was checked.</p></section>')
    f = p / ".organum" / "answer.html"
    f.write_text(page, encoding="utf-8", newline="\n")
    return f, got["links"], re.findall(r"\(✗ [^`()]*: `[^`]*`\)", got["text"])          # and the links that led nowhere


def show(p, text=None):
    """Draw an answer, keep its text for the next time, and open the page in the person's browser."""
    kept = p / ".organum" / "answer.md"
    if text is None:
        if not kept.is_file(): raise ValueError("no answer was shown yet")
        text = kept.read_text(encoding="utf-8")
    f, links, lost = draw(p, text)
    kept.write_text(text, encoding="utf-8", newline="\n")
    if os.environ.get("ORGANUM_VIEW") != "closed":
        if os.name == "nt": os.startfile(f)
        else: webbrowser.open(f.as_uri())
    return f, links, lost


TOOL = {"name": "show_answer", "description": """Show the person your final answer as a page in their browser, where every confirmed sentence opens onto its range, what it assumes and the records it rests on.
Give the whole answer in Markdown. Where a sentence states what a proved answer says, link that whole sentence: [the sentence](organum:NAME), with the name that `answer` kept it under, such as Answers.First.answer.
Link only what the statement really says. Leave the rest without a link, and never write a check mark yourself. Without `text` it draws your last answer again, as things stand now.""",
        "inputSchema": {"type": "object", "properties": {"text": {"type": "string"}}}}


def serve(at):
    sys.stdin.reconfigure(encoding="utf-8"); out, sys.stdout = sys.stdout, sys.stderr          # only answers may go to stdout
    out.reconfigure(encoding="utf-8", newline="\n")
    for l in sys.stdin:
        m = json.loads(l)
        if "id" not in m: continue
        a = {"jsonrpc": "2.0", "id": m["id"]}
        if m["method"] == "initialize": a["result"] = {"protocolVersion": m["params"]["protocolVersion"], "capabilities": {"tools": {}}, "serverInfo": {"name": "view", "version": "0.1"}}
        elif m["method"] == "tools/list": a["result"] = {"tools": [TOOL]}
        elif m["method"] == "tools/call":
            try:
                f, links, lost = show(project(at), m["params"].get("arguments", {}).get("text"))
                said, bad = f"Shown in the person's browser ({f.name}).\n" + ("\n".join([f"{v['name']}: {v['words'] or v['kind']}" for v in links.values()] + [f"no link: {l}" for l in lost]) or "No sentence is linked to a statement, so nothing in it was checked"), False
            except Exception as x: said, bad = f"Not shown. {x}", True
            a["result"] = {"content": [{"type": "text", "text": said}], "isError": bad}
        elif m["method"] == "ping": a["result"] = {}
        else: a["error"] = {"code": -32601, "message": "not known here"}
        print(json.dumps(a), file=out, flush=True)


PAGE = (Path(__file__).parent / "page.html").read_text(encoding="utf-8")


def project(at):
    """The project at this place, above it, or the only one directly inside it."""
    at = Path(at).resolve()
    found = [d for d in (at, *at.parents) if (d / "organum.toml").is_file()][:1] or [f.parent for f in at.glob("*/organum.toml")]
    if len(found) != 1: raise ValueError(f"{at} is not an Organum project")
    return found[0]


def main():
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[2:] == ["serve"]: return serve(sys.argv[1])
    try: f, *_ = show(project(sys.argv[1]), Path(sys.argv[2]).read_text(encoding="utf-8") if sys.argv[2:] else None)
    except (ValueError, OSError) as x: sys.exit(f"✗ {x}")
    print(f)


if __name__ == "__main__": main()
