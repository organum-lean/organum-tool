"""A separate AI for each paper, in a closed project in the cloud that holds Team.lean. The main session is the lead: it names the papers, starts a worker for
each, and puts the tree together. A worker is a sub-agent of Claude Code. Its id reaches us from Claude Code's hook, tied to each single request, so no AI can
say that it is another. What a worker may do is decided here, and Lean checks the log afterwards (Team.lean)."""
import json, re
from . import closed

CHALLENGE = "OneWorkerEach"
LEAD, WORKER = {"paper", "ready", "certify", "finish", "notes"}, {"search", "open", "fetch", "sentences", "quote", "record", "program", "run", "sample", "method", "begin"}      # the rest is for both
NAME = r"[A-Z]\w{0,30}"


def on(): return (closed.P / closed.NAME / "Team.lean").exists()
def papers(): return {e["asked"]: e["about"] for e in closed.steps() if e["door"] == "paper"}
def paper_of(who): return next((e["about"] for e in closed.steps() if e["door"] == "begins" and e["asked"] == who), "")
def me(): return paper_of(closed.WHO)


def same(address):
    """An address without what doesn't matter, so that two ways to write one paper count as one."""
    a = re.sub(r"^https?://(www\.|export\.|dx\.)?", "", address.strip().lower()).rstrip("/")
    if m := re.match(r"arxiv\.org/(?:abs|pdf|html|e-print|src|format)/(.+?)(?:v\d+)?(?:\.pdf)?$", a): return "arxiv " + m[1]
    return a


def makers():
    """What was made for which paper: records, Lean modules, questions, and the saved files that its workers opened."""
    out, of = {}, {e["asked"]: e["about"] for e in closed.steps() if e["door"] == "begins"}
    for e in closed.steps():
        if not (p := of.get(e["who"])): continue
        if e["door"] in ("record", "quote", "sentences"): out.setdefault(("record", e["asked"].split(":")[0]), p)
        elif e["door"] == "draft": out.setdefault(("module", e["asked"]), p)
        elif e["door"] == "method": out.setdefault(("question", e["asked"]), p)
        elif e["door"] == "open": out.setdefault(("file", f"{e['got'][:16]} {p}"), p)
    for f in (closed.P / "trace" / "made").glob("*"): out.setdefault(("record", f.name), f.read_text(encoding="utf-8").strip())
    return out


def refused(door, a):
    """Why this one may not do this, or None."""
    p, lead = me(), closed.WHO == "AI"
    if lead and door in WORKER: return f"the lead does none of the work on a paper. Name the paper with `paper`, and start a worker for it with the tool Agent: subagent_type \"paper\", and a prompt whose first line is PAPER and its name"
    if not lead and door in LEAD: return "that is for the lead. Say in your report what it should do"
    if not lead and door != "begin" and not p: return "begin with `begin`, and the name of your paper"
    if not lead and door == "begin" and p: return f"you work on {p}, and a worker has one paper only"
    made = makers()
    of = lambda kind, n: made.get((kind, n))
    text = str(a.get("text", ""))
    if door == "draft" and lead and re.search(r"\b(?:Question|Argument)\b", bare(text)): return "a question or an argument belongs to a paper, so a worker of that paper writes it"
    if door == "draft" and (o := of("module", str(a.get("module")))) and o != p: return f"the module {a['module']} belongs to {o}. Choose another name"
    if door == "method" and (o := of("question", str(a.get("name")))) and o != p: return f"the name {a['name']} belongs to a question of {o}. Choose another"
    if door == "answer":
        o = of("question", str(a.get("challenge")))
        if lead and o: return f"a worker of {o} answers {a['challenge']}. Start one for it"
        if not lead and o != p: return f"{a.get('challenge')} isn't a question of {p}"
    if door == "wrong" and not lead and of("record", str(a.get("name"))) != p: return "that isn't a record of your paper"
    if lead: return None
    if door in ("draft", "answer") and (odd := sorted(n for (k, n), o in made.items() if k == "record" and o != p and re.search(rf"\b{re.escape(n)}\b", bare(text)))):
        return f"{', '.join(odd)} belongs to another paper. Use what that paper hands on: the definitions in its Lean modules, not its records"
    if door == "read":
        f = str(a.get("file", ""))
        stem = f.rsplit("/", 1)[-1].split(".")[0]
        if re.match(r"(?:\./)*(?:data|prog)/", f) or "/Data/" in f:
            if (o := of("record", closed.called(stem))) and o != p: return f"{closed.called(stem)} is a record of {o}. Read what that paper hands on: its Lean modules and accepted answers"
        if re.match(r"(?:\./)*(?:trace|tree)", f): return "that is for the lead"
    if door == "open" and (o := next((n for n, x in papers().items() if same(x) == same(str(a.get("address", "")))), p)) != p: return f"that is the paper {o}, which has workers of its own. If you need something from it, say so in your report"
    if door in ("sentences", "quote") and not of("file", f"{str(a.get('file', ''))[:16]} {p}"): return "open the paper yourself first, with `open` and its address"
    return None


def bare(text): return re.sub(r'(?s)/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"', " ", text)


def paper(name, address, why):
    """For the lead: name a paper that gets a worker of its own, also the text itself. name: short, such as Riess2016. address: where it can be opened. why: what needs it, in one line. Then start its worker with the tool Agent: subagent_type "paper", and a prompt whose first line is `PAPER NAME`."""
    if not re.fullmatch(NAME, name): raise ValueError("give a short name that begins with a capital letter, such as Riess2016")
    if not re.match(r"https?://\S+$", address) or not why.strip(): raise ValueError("give its address, and why it is needed")
    for n, x in papers().items():
        if n == name or same(x) == same(address): raise ValueError(f"{n} is there already, with the address {x}")
    closed.note("paper", name, why.encode(), about=address)
    return f"{name} is named. Start its worker with the tool Agent: subagent_type \"paper\", first line of the prompt `PAPER {name}`"


def begin(paper):
    """For a worker, first of all: say which paper you were given. You can't change it afterwards."""
    if paper not in papers(): raise ValueError(f"the lead has named no paper {paper}. There are: {', '.join(papers()) or 'none'}")
    earlier = [e["asked"] for e in closed.steps() if e["door"] == "begins" and e["about"] == paper]
    closed.note("begins", closed.WHO, b"", "software", paper)
    made, answered = makers(), {e["asked"] for e in closed.steps() if e["door"] == "accepted"}
    own = lambda kind: [n for (k, n), o in made.items() if k == kind and o == paper]
    others = {}
    for (k, n), o in made.items():
        if o != paper and k == "module": others.setdefault(o, []).append(f"{closed.NAME}/{n}.lean")
    done = closed.certified()
    return f"You work on {paper}: {papers()[paper]}\n" + (f"Others worked on it before you ({len(earlier)}), and you go on from what they left. " if earlier else "Nobody has worked on it yet. ") + \
        f"Records: {', '.join(own('record')) or 'none'}. Lean modules: {', '.join(own('module')) or 'none'}. Questions: " + \
        (", ".join(f"{q} ({'answered' if q in answered else 'certified, so answer it' if q in done else 'not certified'})" for q in own("question")) or "none") + \
        "\nWhat other papers hand on, which you can read and import: " + ("; ".join(f"{o}: {', '.join(x)}" for o, x in others.items()) or "nothing yet")


def keep_name(name):
    """A record that a program gave belongs to the paper of the worker that ran it."""
    if on() and (p := me()):
        f = closed.P / "trace" / "made" / name
        f.parent.mkdir(parents=True, exist_ok=True); f.write_text(p + "\n", encoding="utf-8")


def tree(found):
    """Why this tree can't be handed in: found holds each question with the paper of its sentence."""
    made = makers()
    if odd := [f"{q} hangs from {s} and was planned by {made.get(('question', q), 'nobody')}" for q, s in found if made.get(("question", q)) != s]: return "each question has to be planned by a worker of the paper from which it hangs: " + "; ".join(odd)


def start(event):
    """Claude Code asks whether the main session may start this sub-agent. Gives why not, or None."""
    a = event.get("tool_input") or {}
    if event.get("agent_id"): return "a worker can't start others. Say in your report which paper needs one"
    if odd := [k for k in a if k not in ("description", "prompt", "subagent_type", "run_in_background")]: return f"start a worker without {', '.join(odd)}"
    if a.get("subagent_type") != "paper": return "only workers for a paper can be started: subagent_type \"paper\""
    m = re.match(rf"\s*PAPER ({NAME})\s*(?:\n|$)", str(a.get("prompt", "")))
    if not m or m[1] not in papers(): return "the first line of the prompt has to be PAPER and a name that you gave with `paper`, and nothing else"


def stopped(event):
    """Keeps what the lead told a worker and what it reported, for a reader."""
    first = ""
    try:
        for l in open(event["agent_transcript_path"], encoding="utf-8"):
            c = (json.loads(l).get("message") or {})
            if c.get("role") == "user": first = c["content"] if isinstance(c["content"], str) else "\n".join(b.get("text", "") for b in c["content"]); break
    except (OSError, KeyError, ValueError, TypeError): first = "couldn't be read"
    f = closed.P / "trace" / "workers" / f"{re.sub(r'\W', '', event['agent_id'])}.json"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(json.dumps({"worker": event["agent_id"], "paper": paper_of(event["agent_id"]), "told": first, "reported": event.get("last_assistant_message", "")}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
