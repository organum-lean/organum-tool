"""organum: work on Organum entries on your own machine.

  organum new NAME         start a project in a new folder, with a small example
  organum record WHAT      enter data as a record, after you saw it: a file, an https address, or --typed for rows you type.
                           With --ask "what to look for", your AI reads it from a paper or a picture.
                           Without WHAT: enter again every file that changed
  organum enter [NAME]     look again at data that is not entered yet, and enter it
  organum ai               the AI you connected, to read papers and pictures for you
  organum compare NAME     say that you compared a record with its source
  organum retract NAME     say that a record is wrong, where readers of the project see it
  organum find [WORDS]     what is known here: claims, records, words and challenges that match;
                           with --published, what others published that passed Organum's check
  organum use OWNER/NAME   use what somebody published, in your own work; without a name, see whether anything in use changed
  organum show NAME        one statement: whether it holds, who certified what it answers, and the records it rests on
  organum claims           the claims of the paper, how each is tested and where it stands
  organum freeze CLAIM     save a claim as it is, just before its test runs
  organum check            check data, proofs, challenges, software and the paper's sentences
  organum certify NAME     say that a challenge's Lean asks for what its words say; with --explain, your AI puts the Lean in plain words first
  organum answer NAME FILE check somebody's answer to a challenge, and keep it if it is right
  organum who              your number and name in Organum, to give to others and to use on another computer
  organum page             the last check as one page to read: what is claimed, and what it rests on
  organum remove NAME      take a record out of the project; with --example, the example a new project starts with
  organum log              what has been done here (private unless you publish it)
  organum publish          publish the project in your own repository on GitHub, where Organum's check runs and GitHub signs that it passed
  organum push             (for Organum's shared library, not open yet) put the project in Organum's form and run Organum's own checks on it

A project can add its own commands, file readers and languages: see "Plug-ins" in the guide,
https://github.com/organum-lean/organum-tool/blob/main/GUIDE.md

Everything stays on your machine until you type `organum publish`.
"""
import argparse, datetime, difflib, json, re, sys
from pathlib import Path

from . import again, ai, base, before as bef, challenges as chal, claims as cl, entering as ent, explain as exp, me, page as pg, plugins, records as rec, sentences, share, software, trust, why
from .platform import Log, describe, files_hash, fingerprint, organum
from .project import Problem, Project, build, find_lean, short as whose, write
from .push import prepare
from . import show as showing
from .template import example, template, without_example

STANDARD = chal.STANDARD


def ask(value, question, options=None):
    """What was given, or the person's answer if there is someone at a terminal to ask."""
    while not value and sys.stdin.isatty():
        said = input(question + (f" ({', '.join(options)})" if options else "") + ": ").strip()
        value = said if not options or said in options else None
    return value


def new(a):
    root = Path(a.name)
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", a.name): raise Problem("the name must be one capitalised word, such as Ponds")
    if root.exists(): raise Problem(f"{a.name} exists already")
    if a.submitter: who, called = a.submitter, a.called or a.submitter
    elif mine := me.read(): who, called = mine[0], a.called or mine[1]
    else:
        called = ask(a.called, "The name people see beside your work")
        if not called: raise Problem("say which name people see beside your work: --called \"Your name\"")
        who, called = me.draw(called)
        print(f"Your number in Organum is {who}. Every record you enter carries it. It is kept in {me.settings()}")
    if not trust.TAG.fullmatch(who): raise Problem(f"{who!r} is not a number in Organum, such as 4827105936. Leave out --submitter to get one")
    for f, text in template(a.name, who, called).items(): write(root / f, text)
    p = Project(root)
    rec.refresh(p)
    enter(p, Log(p))
    print(f"Started {a.name}. It holds a small example that already checks:\n  cd {a.name}\n  organum check")


def who(a):
    """Your number and name on this computer; with a number, use that one from now on."""
    mine = me.read()
    if a.number:
        if not trust.TAG.fullmatch(a.number): raise Problem(f"{a.number!r} is not a number in Organum, such as 4827105936")
        mine = me.keep(a.number, a.called or (mine[1] if mine and mine[0] == a.number else None) or a.number)
    elif a.called: mine = me.keep(mine[0], a.called) if mine else me.draw(a.called)
    if not mine: raise Problem("you have no number yet. `organum who --called \"Your name\"` draws one, and so does your first `organum new`")
    print(f"You are {mine[1]}, number {mine[0]}. New projects here use both. A project that exists keeps what its organum.toml says.\nOn another computer: organum who {mine[0]} --called \"{mine[1]}\"")


def record(a):
    p = Project()
    if not a.file and not a.typed:
        def again_seen(r):
            if a.unseen: ent.seen(p, r)
            elif not sys.stdin.isatty(): raise Problem(f"{ent.preview(p, r)}\n\n{r['name']} changed since {r['looked_by']} looked at it. {HOW_TO_LOOK.format('record', r['name'])}")
            elif ent.look(p, r): ent.seen(p, r, p.who)
            else: raise Problem(f"{r['name']} was left as it was. Correct {r['file']}, then run `organum record` again")
        for r in p.records:      # a copied project: its records would pass as this person's
            f = rec.lean_file(p, r)
            if f.is_file() and (m := re.search(r'submitter := "([^"]*)"', f.read_text(encoding="utf-8"))) and m[1] != p.submitter:
                print(f"! {r['name']} was entered by {m[1]}, and will now say that {p.submitter} entered it. If that isn't you too, don't: take their project in with `organum use`, and the record stays theirs")
        done = rec.refresh(p, again_seen)
        enter(p, Log(p))
        print("\n".join(f"wrote {f}" for f in done) or "nothing changed")
        return 0
    return settle(p, ent.begin(p, a, ask), a.unseen)


HOW_TO_LOOK = ("Nothing is entered until a person has looked at it. In a terminal of your own: organum {0}\n"
               "In Claude Code: /organum:enter {1}\n"
               "If nobody will look, add --unseen, and the record will say so")


def enter_draft(a):
    """Look at a draft again, as it is now, and enter it."""
    p = Project()
    if not a.name:
        print("Waiting for somebody to look: " + (", ".join(ent.waiting(p)) or "nothing"))
        return 0
    return settle(p, ent.draft(p, a.name), a.unseen)


def settle(p, r, unseen):
    """Show a draft to the person, and make it a record if they say so."""
    if unseen: print(ent.preview(p, r)); print(); entered(p, ent.seen(p, r)); return 0
    if not p.submitter: raise Problem("organum.toml: say who you are, with `submitter`")
    if not sys.stdin.isatty(): raise Problem(ent.preview(p, r) + "\n\n" + HOW_TO_LOOK.format("enter " + r["name"], r["name"]))
    if ent.look(p, r): entered(p, ent.seen(p, r, p.who)); return 0
    ent.save(p, r)
    print(f"Nothing is entered. The table is {r['file']}: correct it, then `organum enter {r['name']}`. Or drop it: `organum remove {r['name']}`")
    return 1


def entered(p, r):
    """Make a draft a record. Lean refuses it if something that must be known is not."""
    rec.lean_text(p, r, "2000-01-01")
    toml = p.root / "organum.toml"
    write(toml, toml.read_text(encoding="utf-8").rstrip() + "\n\n" + rec.entry(r))
    ent.drop(p, r["name"])
    p = Project(p.root)
    rec.refresh(p, only=r["name"])
    enter(p, Log(p))
    print(f"✓ {r['name']} is a record. Use it with `import {p.lean[0]}.Data.{rec.capital(r['name'])}`, as `{r['name']}.value`")


def reentered(p, r):
    """Write a record again that changed, after somebody looked at what it is now."""
    rec.note_look(p, r)
    p = Project(p.root)
    rec.refresh(p, only=r["name"])
    enter(p, Log(p))


def connect(a):
    """The person's own AIs: show them, add one, choose one, or try one."""
    all_, use = ai.known()
    if a.do == "add":
        if not a.name or not re.fullmatch(r"[A-Za-z][\w-]*", a.name, re.ASCII) or a.name == "use": raise Problem("give it a name of one word: organum ai add mine ...")
        c = {k.rstrip("_"): v for k in ("command_", "address", "model", "key") if (v := getattr(a, k))}
        ai.sound(c)
        ai.keep(all_ | {a.name: c}, a.name)
        print(f"✓ {a.name} is connected, and is the one in use. It's kept in {ai.settings()}, for you alone. Try it: organum ai try")
    elif a.do in ("use", "remove"):
        if a.name not in all_: raise Problem(f"no AI called {a.name}. There are: {', '.join(all_) or 'none'}")
        if a.do == "remove": del all_[a.name]; use = use if use in all_ else next(iter(all_), "")
        else: use = a.name
        ai.keep(all_, use)
        print(f"in use: {use or 'none'}")
    elif a.do == "try":
        c = ai.chosen(a.name)
        print(f"Asking {ai.where(c)} for one word ...", flush=True)
        said, who = ai.ask(c, "This is a test of the connection. Answer with the one word: ready")
        print(f"✓ {who} answered: {ent.plain(said.strip(), 200)}")
    elif all_:
        for n, c in all_.items(): print(f"{'*' if n == use else ' '} {n}: {c.get('model')}, through {ai.where(c)}" + (f", key in {c['key']}" if c.get("key") else ""))
    else: print("No AI is connected, and none is needed: only `organum record FILE --ask` and `organum certify NAME --explain` use one.\n" + ai.HOW)


def ids(p):
    """The current id and origin of each record entered from a data file, by name."""
    return {r["name"]: (r["name"] + "@" + fingerprint(rec.lean_file(p, r).read_text(encoding="utf-8")),
                        rec.origin(p, r)) for r in p.records if rec.lean_file(p, r).is_file()}


def enter(p, log, more=()):
    known = set(log.entered())
    for i, origin in [*ids(p).values(), *more]:
        if i not in known: log.do({"record": {"id": i, "origin": origin}}); known.add(i)


def record_ids(p, index):
    """The id of every record of the project, by its Lean name, and the origin of those written in Lean: a record's id
    comes from its data file, or from its text if it was written in Lean."""
    here, by_name, more, mods = ids(p), {}, [], p.modules()
    for e in index:
        if e["kind"] != "record": continue
        short = e["name"].rsplit(".", 1)[-1]
        if e["name"] == f"Organum.{p.name}.{short}" and short in here: by_name[e["name"]] = here[short][0]; continue
        lines = mods[e["module"]].read_text(encoding="utf-8").splitlines()[e["lines"][0] - 1:e["lines"][1]]
        by_name[e["name"]] = short + "@" + fingerprint("\n".join(lines))
        more.append((by_name[e["name"]], route if (route := e["intake"]["route"]) != "<not a literal>" else "written in Lean"))
    return by_name, more


def retract(a):
    p = Project()
    log = Log(p)
    found = [i for i in log.entered() if i == a.name or i.split("@")[0] == a.name]
    if not found: raise Problem(f"no record {a.name}")
    if (now := ids(p).get(a.name, ("",))[0]) in found: found.append(now)      # a file put back as it was has an older id
    answer = log.do({"retract": {"id": found[-1], "reason": a.reason}})
    f = rec.note(p, "retractions", found[-1], {"record": found[-1], "reason": a.reason, "by": p.who, "when": log.steps[-1]["time"],
                                               "claims": [c for c, i in answer["flagged"] if i == found[-1]]})
    print(f"retracted {found[-1]}")
    for claim, i in answer["flagged"]:
        if i == found[-1]: print(f"  {claim} rests on it")
    print(f"  kept in {f.relative_to(p.root).as_posix()}. Commit it, and whoever reads the project sees it")


def compare(a):
    """Keep that somebody compared a record with its source."""
    p = Project()
    if a.ai is not None and not a.ai.strip(): raise Problem("name the AI: --ai NAME")
    if bad := rec.stale(p): raise Problem("\n".join(bad) + "\nrun `organum record`")
    known = {k: v[0] for k, v in ids(p).items()}
    if a.name not in known: known = {n.rsplit(".", 1)[-1]: i for n, i in ((again.last(p) or {}).get("records", {})).items()} | known       # written in Lean
    if a.name not in known: raise Problem(f"no record {a.name}. There are: {', '.join(known) or 'none'}")
    if not a.ai and not sys.stdin.isatty(): raise Problem("run this in a terminal and answer yourself. An AI must say that it is one, with --ai NAME, and readers will see it")
    source = ask(a.source, "What did you compare it with")
    rows = ask(a.rows, "Which rows (all, or for example: 20 of 719, picked at random)")
    if not source or not rows: raise Problem("say what it was compared with, and which rows: --source \"table 2 of the paper\" --rows all")
    if not a.ai:
        said = input(f'Does {a.name} say what the source says, in those rows? Type "yes": ')
        if said.strip().lower() != "yes": raise Problem(f"not kept. Correct the data file, run `organum record`, and compare again")
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    f = rec.note(p, "compared", known[a.name], {"record": known[a.name], "source": source, "rows": rows, "by": a.ai or p.who, "ai": bool(a.ai), "when": now})
    print(f"✓ {a.name}: {rec.compared_by(json.loads(f.read_text(encoding='utf-8')))}\n  kept in {f.relative_to(p.root).as_posix()}; commit it with the record")

def remove(a):
    p = Project()
    if a.example:
        print("took the example out: " + ", ".join(without_example(p)) + ". What you added yourself is as it was"); return
    if a.name and share.KEY.fullmatch(a.name): share.leave(p, a.name); print(f"took {a.name} out of the project"); return
    if not a.name: raise Problem("say which record: organum remove NAME. For the example: organum remove --example")
    if a.name in ent.waiting(p) and not any(r.get("name") == a.name for r in p.records):
        r = ent.draft(p, a.name); ent.drop(p, a.name)
        print(f"dropped the draft {a.name}; {', '.join([r['file'], *r.get('originals', [])])} is still there"); return
    print(f"took {a.name} out of the project; {rec.remove(p, a.name)} is still there")


def check(a):
    p = Project()
    p.last_check.unlink(missing_ok=True)
    heard = share.heed(p)
    log, hashed, after = Log(p), files_hash(p), {}
    (p.root / ".organum" / "again.json").unlink(missing_ok=True)
    def failed(): log.do({"check": {"files": hashed, "passed": False, "records": [], "claims": []}})
    try:
        bad = rec.stale(p)
        if bad: raise Problem("\n".join(bad) + "\nrun `organum record`")
        if p.records: print(f"✓ data      {len(p.records)} records match their files")
        theirs = share.used(p)
        for k in theirs.values(): print(f"✓ used      {k.project} by {k.by()}, signed and unchanged{k.helped()}")
        entries = organum() / "scripts" / "Entries.lean"
        if p.mathlib: base.ready(p.root)
        build(p.root, why.explain, lambda out: again.report(p, out, entries, lambda index: record_ids(p, index)[0], after))
        index = p.index(entries)
        extra = [f"{e['name']} uses {', '.join(sorted(set(e['axioms']) - STANDARD))}" for e in index if set(e["axioms"]) - STANDARD]
        if extra: raise Problem("not proved from Lean's three axioms alone:\n" + "\n".join(extra))
        claims = [e for e in index if e["kind"] == "claim"]
        print(f"✓ proofs    {len(claims)} claims hold")
        if p.mathlib: print(f"{'✓' if base.FINGERPRINT else '!'} mathlib   {base.told()}")
        others = share.asked(p)
        told, stated = cl.read(p, index, {**chal.saved(p), **others})
        by_name, more = record_ids(p, index)
        before = again.last(p)
        if before and (line := again.held(before, by_name, claims)): print(line)
        asked = chal.state(p, told, by_name, index) + chal.theirs(p, told, others)
        late = [f"{s['name']} changed since it was {s['certified']}. Change it back, or read it again: organum certify {s['name'].removeprefix('Organum.')}"
                for s in asked if not s["same"]]
        if late: raise Problem("\n".join(late))
        late = [f"{s['name']} changed since version {s['versions'][-1]['version']} was frozen. Change it back, or save it as a new version: "
                f"organum freeze {s['name']} --results seen|unseen --note \"why it changed\"" for s in stated if s["changed"]]
        if late: raise Problem("\n".join(late))
        said, wrong = sentences.compare(p, told)
        if wrong: raise Problem("the paper and its claims differ:\n" + "\n".join("  " + w for w in wrong))
        if p.paper: print(f"✓ paper     {len(said)} sentences say what their claims say")
    except Problem:
        if after: write(p.root / ".organum" / "again.json", json.dumps({"files": hashed, **after}) + "\n")
        failed(); raise
    enter(p, log, more)
    again.keep(p, by_name, claims)
    told_of = rec.notes(p, "retractions")                       # what others who hold the project said is wrong
    for i, note in told_of.items():
        if i in log.entered() and i not in log.ask()["retracted"]: log.do({"retract": {"id": i, "reason": note["reason"]}})
    seen = {n: rec.compared_by(c) for n, i in by_name.items() if (c := rec.notes(p, "compared").get(i))}
    lost, gone = share.standing(p, {r for c in claims for r in c["records"]})
    results, loose = [], []
    if p.software or p.links:
        try: loose = software.load(p); results = software.compare(p, index)
        except Problem: failed(); raise
        for r in results:
            print(f"✓ software  {r['text']} agree on {r['tried']}" if r["ok"] else f"✗ software  {r['text']}: {r['why']}")
        if loose: print(f"  not linked to a Lean definition: {', '.join(loose)}")
    ok = all(r["ok"] for r in results)
    answer = log.do({"check": {"files": hashed, "passed": ok, "records": sorted(set(by_name.values())),
                               "claims": [[c["name"], [by_name[r] for r in c["records"] if r in by_name]] for c in claims]}})
    if left := ent.waiting(p): print(f"  not entered yet: {', '.join(left)} (organum enter NAME)")
    if a.claims or len(claims) <= 12:
        print("\nClaims, and the records each rests on:")
        for c in claims: print(f"  {c['name'].removeprefix('Organum.')}: {', '.join(whose(r) for r in c['records']) or 'no record'}")
    loose_figures = cl.typed(told, claims, stated)
    if loose_figures:
        print(f"\n! {again.count(len(loose_figures), 'claim has', 'claims have')} figures or text but no record: {again.names(loose_figures, 6)}. That's fine for mathematics and made-up examples.\n"
              "  Figures you measured or read somewhere belong in a record, so that readers see where they came from.")
    if seen:
        print("\nRecords compared with their source:\n" + "\n".join(f"  {n.rsplit('.', 1)[-1]}: {c}" for n, c in seen.items()))
        if rest := [n.rsplit(".", 1)[-1] for n in by_name if n not in seen]: print(f"  not yet: {again.names(rest)}")
    if told_of: print("\nRetracted:\n" + "\n".join(f"  {rec.retracted_as(t)}" for t in told_of.values()))
    if asked: print("\nChallenges:\n" + "\n".join(chal.lines(asked)))
    if p.before: print("\nAnswers put to use:\n" + "\n".join(bef.used(p, asked)))
    if stated: print("\n" + cl.tree(stated))
    for c in claims:
        for r in c["records"]:
            if r in lost: print(f"! {c['name'].removeprefix('Organum.')} rests on {whose(r)}, which no longer stands: {lost[r]}")
    for r, at in gone.items(): print(f"  The source of {whose(r)} is gone: {at} doesn't publish it any more. The copy here is signed, so it still counts")
    for line in heard: print(line)
    for claim, i in answer["flagged"]: print(f"! {claim} rests on {i}, which was retracted")
    # for commands the project adds; the tool never reads it
    mods = p.modules()
    lines = {e["name"]: "\n".join(mods[e["module"]].read_text(encoding="utf-8").splitlines()[e["lines"][0] - 1:e["lines"][1]]) for e in index
             if e["kind"] == "word" and e["lines"]}
    write(p.last_check, json.dumps({
        "passed": ok, "files": hashed,
        "claims": [{"name": c["name"], "records": c["records"], "words": c.get("words", []), "typed": c["name"] in loose_figures, **{k: told.get(c["name"], {}).get(k, "") for k in ("doc", "says")}} for c in claims],
        "records": [{"name": n, "id": i, "doc": told.get(n, {}).get("doc", ""), "compared": seen.get(n, "")} for n, i in by_name.items()]
                   + [{"name": d["name"], "id": d["name"], "doc": share.one_line(k.bundle["words"].get(d["name"], "")), "compared": ""} for k in theirs.values() for d in k.bundle["listing"]
                      if d["kind"] == "record" and any(d["name"] in c["records"] for c in claims)],
        "fallen": lost, "gone": gone,
        "words": [{"name": n, "doc": told.get(n, {}).get("doc", ""), "lean": t} for n, t in lines.items()],
        "stated": stated, "challenges": asked, "sentences": said, "retracted": sorted({i for _, i in answer["flagged"]}), "retractions": [rec.retracted_as(t) for t in told_of.values()],
        "software": [{"text": r["text"], "agrees": r["ok"]} for r in results]}, indent=1, ensure_ascii=False) + "\n")
    write(p.root / ".organum" / "last.json", p.last_check.read_text(encoding="utf-8"))      # kept when a later check fails, to show what was known
    return 0 if ok else 1


def built(p):
    """The project's declarations and claims, whatever the last check said."""
    if p.mathlib: base.ready(p.root)
    build(p.root, why.explain)
    index = p.index(organum() / "scripts" / "Entries.lean")
    return index, cl.read(p, index)[1]


def person_says(question):
    return input(question + '? Type "yes": ').strip().lower() == "yes"


def at_terminal(what):
    if not sys.stdin.isatty(): raise Problem(f"only a person {what}. Run this in a terminal of your own")


def publish(a):
    at_terminal("publishes")
    p = Project()
    if example(p): raise Problem("the frog example of a new project is still here, and it isn't your work. Take it out with `organum remove --example`, then `organum check`")
    share.publish(p, lambda q, old: input(q + (f" [{old}]" if old else "") + ": ").strip() or old, person_says)


def use(a):
    p = Project()
    if not a.project: print("\n".join(share.refresh(p))); return
    def yes(question): at_terminal("says whose work this project uses"); return person_says(question)
    share.use(p, a.project, yes)


def find(a):
    """What the last check found that matches, best first."""
    if a.published:
        try: allowed = share.notes(Project())["people"]
        except Problem: allowed = {}
        print("\n".join(share.find([w.lower() for w in a.words], allowed, sys.stdin.isatty() and sys.stdout.isatty(), a.no_ai))); return
    p = Project()
    if not p.last_check.is_file(): raise Problem("no finished check to look in. Run `organum check` first")
    last, wanted = json.loads(p.last_check.read_text(encoding="utf-8")), [w.lower() for w in a.words]
    rows = ([("claim", c["name"], c["doc"], [c["says"], "rests on: " + (", ".join(whose(r) for r in c["records"]) or "no record")]) for c in last["claims"]]
            + [("challenge", c["name"], c["says"], [c["certified"]]) for c in last["challenges"]]
            + [("record", r["name"], r["doc"], [r["id"]]) for r in last["records"]]
            + [("word", w["name"], w["doc"], []) for w in last["words"] if w["name"] not in {c["name"] for c in last["challenges"]}])
    score = lambda r: sum(w in " ".join([*r[:3], *r[3]]).lower() for w in wanted)
    found = sorted((r for r in rows if not wanted or score(r)), key=lambda r: -score(r))
    if last["files"] != files_hash(p): print("! The project changed since this check. Run `organum check` for what holds now.")
    if not last["passed"]: print("! The last check did not pass.")
    for kind, name, doc, more in found[:20]:
        print(f"{kind} {chal.brief(name)}: {' '.join(doc.split())}\n" + "\n".join(f"    {chal.said(p, m)}" for m in more))
    if len(found) > 20: print(f"and {len(found) - 20} more. Use more words")
    if not found: print("nothing here matches. It isn't known in this project")


def show_statement(a):
    """One statement or more, for a person or, with --json, for a program that draws it. With --text, an answer in Markdown whose links are checked."""
    p = Project()
    if a.text: print(json.dumps(showing.linked(p, sys.stdin.read()), ensure_ascii=False)); return
    if not a.names: raise Problem("say which: organum show NAME")
    views = showing.views(p, a.names)
    print(json.dumps(views, ensure_ascii=False) if a.json else "\n\n".join(showing.text(v) for v in views))


def claims(a):
    p = Project()
    if not p.claims: raise Problem("no [[claims]] in organum.toml yet. Start with the main claim; the guide shows how, under \"Start from your claims\"")
    print(cl.tree(built(p)[1]))


def freeze(a):
    p = Project()
    if a.claim not in cl.entries(p): raise Problem(f"no claim {a.claim} in organum.toml. There are: {', '.join(cl.entries(p)) or 'none'}")
    index, stated = built(p)
    s = next(s for s in stated if s["name"] == a.claim)
    results = ask(a.results, "Has anyone seen its results", ("unseen", "seen"))
    if not results: raise Problem("say whether anyone has seen its results: --results unseen, or --results seen")
    f = cl.freeze(p, index, s, results, a.note).relative_to(p.root).as_posix()
    print(f"froze {p.label(s['lean'])}, version {len(s['versions']) + 1}, as {f}\n"
          "Commit that file and push it before the test runs. Until then only this machine says when it was frozen.")


def to_certify(p, name):
    """A challenge as it is now, and what to read before certifying it."""
    if p.mathlib: base.ready(p.root)
    build(p.root, why.explain)
    index = p.index(organum() / "scripts" / "Entries.lean")
    full = chal.find(index, name)["name"]
    kept = [n for n in chal.saved(p) if any(e["name"] == n for e in index)] if p.before else []
    told = cl.tell(p, {full, *kept})
    by_name = record_ids(p, index)[0]
    helped = list(bef.lines(bef.run(p, "certify", chal.state(p, told, by_name, index, all_here=False)))) if p.before else []
    ch = chal.about(told, full, trust.limits(p, index, [full]).get(full))
    if no := trust.refusals(p, [(full, ch["limits"])]): raise Problem(f"no answer could ever count: {no[full].replace('it rests', f'{chal.brief(full)} itself rests', 1)}")
    return index, ch, by_name, helped


def certify(a):
    p = Project()
    if a.ai is not None and not a.ai.strip(): raise Problem("name the AI: --ai NAME")
    earlier = None
    if a.earlier:
        try: day = datetime.date.fromisoformat(a.earlier)
        except ValueError: raise Problem("--earlier takes a day, such as 2026-12-25")
        if day > datetime.datetime.now(datetime.timezone.utc).date(): raise Problem(f"{a.earlier} has not come yet")
        if not a.evidence: raise Problem("say where a reader can see that it was certified then: --evidence \"commit 1a2b3c4\"")
        if not (a.by or p.who): raise Problem("say who certified it: --by NAME")
        earlier = a.by or p.who, day.isoformat(), a.evidence
    elif a.by or a.evidence: raise Problem("--by and --evidence are for a challenge that was certified before: say when, with --earlier DAY")
    index, ch, by_name, helped = to_certify(p, a.challenge)
    explained = None
    if a.explain:
        print("Asking for an explanation ...", flush=True)
        explained = exp.explain(p, ch, chal.lean_text(p, index, ch))
    c, f = chal.certify(p, index, ch, by_name, a.ai, earlier, helped, explained)
    print(f"✓ {chal.certifier(c)}\n  kept in {f.relative_to(p.root).as_posix()}; commit it with the challenge")


def answer(a):
    p = Project()
    file = Path(a.file).resolve()
    if not file.is_file(): raise Problem(f"no file {a.file}")
    if file in p.modules().values(): raise Problem(f"{a.file} is already part of the project, so `organum check` checks it. Give a file from outside its Lean folders")
    if a.ai is not None and not a.ai.strip(): raise Problem("name the AI: --ai NAME")
    stem = rec.capital(re.sub(r"\W+", "_", a.name or file.stem).strip("_"))
    if not re.fullmatch(r"[A-Z]\w*", stem): raise Problem("name the answer with one word that starts with a letter: --name NAME")
    place = p.root / p.lean[0] / "Answers" / f"{stem}.lean"
    if bad := rec.stale(p): raise Problem("\n".join(bad) + "\nrun `organum record`")
    with again.aside(p, a.challenge) as fallen:
        if place.exists(): raise Problem(f"there is an answer named {stem} already. Give this one another name: --name NAME")
        fallen["replaced"] = not put(p, a, file, stem, place)
        if not fallen["replaced"]: return 1
        for old, now in fallen["moved"]: print(f"  the earlier answer {old} no longer holds, so it moved to {now}")


def put(p, a, file, stem, place):
    """Judge the file, and keep it if it is an answer. True if it was refused."""
    index = p.index(organum() / "scripts" / "Entries.lean")
    kept, others = chal.saved(p), share.asked(p)
    their = [n for n in others if n.removeprefix("Organum.") == a.challenge.removeprefix("Organum.")]
    entry = {"name": their[0], "module": others[their[0]]["module"]} if their else chal.find(index, a.challenge)
    full, short = entry["name"], entry["name"].removeprefix("Organum.").removeprefix(p.name + ".")
    if their: kept[full] = {"ai": others[full]["doubt"]}
    if full not in kept: raise Problem(f"nobody has certified {short} yet, so an answer to it would mean nothing: organum certify {short}")
    told = cl.tell(p, [full])
    by_name, _ = record_ids(p, index)
    if their: told[full]["doc"] = others[full]["says"]
    ch = chal.about(told, full, trust.limits(p, [{"name": n} for n in others[full]["beside"]] if their else index, [full]).get(full))
    if not their and ch["fingerprint"] != kept[full]["fingerprint"]: raise Problem(f"{short} changed since it was {chal.certifier(kept[full])}. Certify it again first")
    try: text = file.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError: raise Problem(f"{a.file} is not saved as UTF-8")
    r, whole, seal = chal.judge(p, file, text, entry["module"], full, stem, a.ai)
    gone = {*Log(p).ask()["retracted"], *rec.notes(p, "retractions")}
    if r["ok"] and (old := sorted({n.rsplit(".", 1)[-1] for x in r["answers"] for n in x["records"] if by_name.get(n) in gone})):
        r = {"ok": False, "why": f"it rests on {', '.join(old)}, which was retracted"}
    if r["ok"] and (old := share.standing(p, {n for x in r["answers"] for n in x["records"]})[0]):
        r = {"ok": False, "why": "; ".join(f"it rests on {whose(n)}, which no longer stands: {w}" for n, w in old.items())}
    if seal is False: print("! compiled without a sealed-off space, which this computer doesn't offer. That matters only for a file from someone you don't trust.")
    if not r["ok"]:
        print(f"✗ refused: {r['why']}")
        return 1
    write(place, chal.described(whole, r["answers"], short))
    try:
        build(p.root)
        no = trust.refusals(p, [(x["theorem"], ch["limits"]) for x in r["answers"]])
    except Problem:
        place.unlink(); raise
    if no:
        place.unlink()
        print(f"✗ refused: {'; '.join(dict.fromkeys(no.values()))}\n  Whose records count is up to whoever asks. To allow more, they change {short}_people or {short}_sources and certify it again")
        return 1
    for x in r["answers"]:
        print(f"✓ accepted: {chal.said(p, x['says'])}")
        if x["defined"]: print(f"  ! the answer itself defines {', '.join(n.rsplit('.', 1)[-1] for n in x['defined'])}. Read what that means")
        print(f"  rests on: {', '.join(whose(n) for n in x['records']) or 'no record'}")
        if not ch["records"] and x["about"]: print("  measured: this is true of what was recorded there. It isn't proved for other cases")
        elif not ch["records"]: print("  ! If the challenge is about results, this shows nothing about them: no source is kept for its data")
    if chal.doubt(kept[full]): print(f"  ! the challenge was {others[full]['certified'] if their else chal.certifier(kept[full])}")
    if their: print(f"  the challenge was {others[full]['certified']}. When you publish this project, the answer is found with it")
    if a.ai: print(f"  made with an AI: {a.ai}")
    elif not sys.stdin.isatty(): print("  if an AI helped to make it, say so with --ai NAME, so that readers know")
    print(f"  kept as {place.relative_to(p.root).as_posix()}")


def page(a):
    p = Project()
    print(f"wrote {pg.make(p, files_hash(p)).relative_to(p.root).as_posix()}")


def show(a):
    p = Project()
    log = Log(p)
    public = set(log.ask()["published"])
    for i, s in enumerate(log.steps): print(f"{i:4} {'public ' if i in public else 'private'} {s['time'][:16].replace('T', ' ')} {p.known.get(s['who'], s['who'])}: {describe(s)}")


def push(a):
    p = Project()
    log = Log(p)
    n, public = len(log.steps), set(log.ask()["published"])
    acts = [next(iter(s["did"].items())) for s in log.steps]
    used = next((v["records"] for k, v in reversed(acts) if k == "check"), [])
    out = {*used, *(i for k, v in acts if k == "push" for i in v["records"])}      # records public after this push
    told = {i for i, (k, v) in enumerate(acts) if k == "retract" and v["id"] in out}
    picked = set(range(n)) if a.show == "all" else {int(x) for x in re.findall(r"\d+", a.show or "")}
    shown = sorted((picked | told) - public)
    answer = log.ask({"push": {"files": files_hash(p), "records": used, "shown": shown}})      # nothing is kept
    if example(p): raise Problem("the frog example of a new project is still here, and it isn't your work. Take it out with `organum remove --example`, then `organum check`")
    if p.mathlib: raise Problem("this project uses Mathlib, and Organum's own repository takes only work on plain Lean. `organum publish` can")
    if share.used(p): raise Problem("this project uses what others published, and Organum's own repository can't take that yet. `organum publish` can")
    print("Preparing a push and running Organum's own checks on it ...", flush=True)
    where = {r["id"]: r["name"] for r in (json.loads(p.last_check.read_text(encoding="utf-8"))["records"] if p.last_check.is_file() else [])}
    wrong = [(where[v["id"]], v["reason"]) for i, (k, v) in enumerate(acts) if i in told and v["id"] in where]
    box, names, errors = prepare(p, answer["lean"] if shown else "", n, wrong)
    if errors:
        print(f"✗ Organum would refuse it ({len(errors)} problems):\n" + "\n".join("  " + e for e in errors[:30]))
        return 1
    print(f"✓ Organum's checks pass. A push would publish {len(names)} files:")
    for f, source in list(names.items())[:12]: print(f"  {source}")
    if len(names) > 12: print(f"  and {len(names) - 12} more")
    if shown: print("with these steps of your log:\n" + "\n".join(f"  {i:4} {describe(log.steps[i])}" for i in shown))
    else: print("and nothing from your log. `organum log` lists its steps; pick any to add with --show 3,5.")
    print(f"Read this first: {pg.make(p, files_hash(p)).relative_to(p.root).as_posix()}")
    print(f"They are in {box.relative_to(p.root).as_posix()}/Organum. Nothing was sent: contributions to Organum are not open yet.")


def added(word, args, own):
    """A command the project adds under [commands]. The tool's own commands come first, so none can be replaced."""
    try: p = Project()
    except Problem: p = None
    if p and word in p.commands: return plugins.command(p, word, args)
    known = [*own, *(p.commands if p else [])]
    near = difflib.get_close_matches(word, known, 1)
    raise Problem(f"no command {word}. " + (f"Did you mean `organum {near[0]}`?" if near else "There are: " + ", ".join(known)))


def main():
    for s in (sys.stdout, sys.stderr): s.reconfigure(encoding="utf-8", errors="replace")
    find_lean()
    ap = argparse.ArgumentParser(prog="organum", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", metavar="COMMAND")
    c = sub.add_parser("new"); c.add_argument("name"); c.add_argument("--called", metavar="NAME", help="the name people see beside your work")
    c.add_argument("--submitter", metavar="NUMBER", help="another number than your own, such as your lab's"); c.set_defaults(run=new)
    c = sub.add_parser("record"); c.add_argument("file", nargs="?"); c.set_defaults(run=record)
    c.add_argument("--name"); c.add_argument("--about", help="what one row is"); c.add_argument("--from", dest="origin", choices=rec.ORIGINS)
    c.add_argument("--detail", help="which program, instrument, person or paper, and how")
    c.add_argument("--originals", action="append", help="the files the table was made from, such as \"data/originals/*.json\"; may be repeated")
    c.add_argument("--made-by", help="the program that makes the table: it gets their paths, one per line, and prints CSV")
    c.add_argument("--typed", action="store_true", help="type the rows yourself")
    c.add_argument("--ask", metavar="WHAT", help="have your AI read the file, and say what to look for: \"each group's size and mean, from table 2\"")
    c.add_argument("--ai", metavar="NAME", help="with --ask: which of your AIs, if not the one in use")
    c.add_argument("--read-by", metavar="AI", help="an AI already read this table from the --originals; the record will say so")
    c.add_argument("--type", action="append", metavar="COLUMN=TYPE", help="a column's type, if not the one chosen for it: Nat, Int, Rat, Bool or String; may be repeated")
    c.add_argument("--unseen", action="store_true", help="enter it although nobody looks at it; the record will say so")
    c.add_argument("--shape", help="the Lean structure its rows have, if a claim was written before the data")
    c = sub.add_parser("enter"); c.add_argument("name", nargs="?"); c.add_argument("--unseen", action="store_true"); c.set_defaults(run=enter_draft)
    c = sub.add_parser("ai"); c.add_argument("do", nargs="?", choices=("add", "use", "try", "remove")); c.add_argument("name", nargs="?"); c.set_defaults(run=connect)
    c.add_argument("--command", dest="command_", help="a program that reads a question on standard input and prints the answer"); c.add_argument("--address", help="an address that speaks the common chat format, ending in /chat/completions")
    c.add_argument("--model", help="which AI it is; records name it"); c.add_argument("--key", metavar="VARIABLE", help="the name of the environment variable that holds your key, never the key")
    c = sub.add_parser("who"); c.add_argument("number", nargs="?"); c.add_argument("--called", metavar="NAME", help="the name people see beside your work"); c.set_defaults(run=who)
    c = sub.add_parser("find"); c.add_argument("words", nargs="*"); c.add_argument("--published", action="store_true", help="look through what others published"); c.add_argument("--no-ai", action="store_true", help="leave out what its author made with an AI"); c.set_defaults(run=find)
    c = sub.add_parser("use"); c.add_argument("project", nargs="?", metavar="OWNER/NAME"); c.set_defaults(run=use)
    c = sub.add_parser("publish"); c.set_defaults(run=publish)
    c = sub.add_parser("show"); c.add_argument("names", nargs="*"); c.set_defaults(run=show_statement)
    c.add_argument("--json", action="store_true", help="for a program that draws it"); c.add_argument("--text", action="store_true", help="read an answer in Markdown and check its links to statements")
    c = sub.add_parser("claims"); c.set_defaults(run=claims)
    c = sub.add_parser("freeze"); c.add_argument("claim"); c.set_defaults(run=freeze)
    c.add_argument("--results", choices=("unseen", "seen"), help="whether anyone has seen the results of its test")
    c.add_argument("--note", help="why it changed, or where its test's rules were fixed")
    c = sub.add_parser("certify"); c.add_argument("challenge"); c.set_defaults(run=certify)
    c.add_argument("--ai", metavar="NAME", help="an AI is certifying, not a person; the challenge will show it")
    c.add_argument("--explain", action="store_true", help="have your AI say in plain words what the Lean asks for, before you answer")
    c.add_argument("--earlier", metavar="DAY", help="it was certified before, on this day (2026-12-25); it keeps that day")
    c.add_argument("--by", help="with --earlier: who certified it, if not you"); c.add_argument("--evidence", help="with --earlier: where that can be seen, such as a commit")
    c = sub.add_parser("answer"); c.add_argument("challenge"); c.add_argument("file"); c.set_defaults(run=answer)
    c.add_argument("--name", help="what to call the answer in the project; by default, the name of its file")
    c.add_argument("--ai", metavar="NAME", help="the AI that helped to make it; readers will see it")
    c = sub.add_parser("page"); c.set_defaults(run=page)
    c = sub.add_parser("retract"); c.add_argument("name"); c.add_argument("--reason", required=True); c.set_defaults(run=retract)
    c = sub.add_parser("compare"); c.add_argument("name"); c.set_defaults(run=compare)
    c.add_argument("--source", help="what you compared it with"); c.add_argument("--rows", help="which rows: all, or for example \"20 of 719, picked at random\"")
    c.add_argument("--ai", metavar="NAME", help="an AI compared it, not a person; readers will see it")
    c = sub.add_parser("remove"); c.add_argument("name", nargs="?"); c.add_argument("--example", action="store_true", help="take out the example a new project starts with"); c.set_defaults(run=remove)
    c = sub.add_parser("check"); c.add_argument("--claims", action="store_true", help="list every claim, however many"); c.set_defaults(run=check)
    c = sub.add_parser("log"); c.set_defaults(run=show)
    c = sub.add_parser("push"); c.add_argument("--show", help="steps of your log to publish too: 3,5 or all"); c.set_defaults(run=push)
    word = sys.argv[1] if len(sys.argv) > 1 else None
    try:
        if word is None: ap.print_help(); sys.exit(0)
        if not word.startswith("-") and word not in sub.choices: sys.exit(added(word, sys.argv[2:], sub.choices))
        a = ap.parse_args()
        sys.exit(a.run(a) or 0)
    except Problem as e: print(f"✗ {e}", file=sys.stderr); sys.exit(1)
