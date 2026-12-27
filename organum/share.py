"""Publishing a project in its author's own repository, and using what others published. This part only moves files and collects
facts. What may be published, what may be used and what no longer stands is decided in Lean (Organum/PlatformShared.lean).

A published project is one file, NAME_NUMBER.zip: `bundle.json`, with every declaration as plain data, and `attestation.json`,
GitHub's signature that Organum's own check passed on it. Nothing of its author ever runs here: Lean's kernel reads the data."""
import base64, functools, hashlib, io, json, os, re, tempfile, time, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

from . import base, records as rec
from .platform import files_hash, organum, shared
from .project import HERE, Problem, build, run, write

HUB = "https://github.com/"
# Organum's own check, by the exact commits of the versions that count. Whatever name one is called by, a commit's content can't change.
WORKFLOW = HUB + "organum-lean/organum-tool/.github/workflows/check-and-attest.yml"
CHECKS = [f"{WORKFLOW}@{c}" for c in ("5051bbef8029f55b9656f199b5cb71003c6d70dd", "3864b877aa51319b1317e189f3d353844e0c316c", "e40753f6f16ef97fd5ea205aabbf57fa9d559d20", "cc1835c5b1a25f1a473af87d1bbc2d93f8e4006c", "e3a050faec8400924c9cebe62d86657e23273839")]
BLOCKLIST = "https://raw.githubusercontent.com/organum-lean/organum-tool/main/blocklist.txt"
OURS = "organum-lean"      # the account of Organum's own projects
LARGEST = 100 * 2**20      # bytes, of a published file once unpacked
FORMAT, TAG = 1, "organum-"
KEY = re.compile(r"([A-Z]\w*)_([1-9]\d{9})", re.ASCII)


def toolchain(): return (HERE / "core" / "lean-toolchain").read_text(encoding="utf-8").strip()


def digest(data): return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------- one published file

class Package:
    """A published file, read. `facts` are what its signature says, or None."""
    def __init__(self, data):
        self.zip = data
        try:
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                if sum(i.file_size for i in z.infolist()) > LARGEST: raise Problem("the published file is too large")
                self.raw, attestation = z.read("bundle.json"), z.read("attestation.json")
        except (zipfile.BadZipFile, KeyError, EOFError, OSError): raise Problem("this is not a file that Organum's check published")
        self.bundle, self.digest = sound(self.raw), digest(self.raw)
        self.project, self.number, self.key = self.bundle["project"], self.bundle["number"], f"{self.bundle['project']}_{self.bundle['number']}"
        self.facts = attested(attestation)

    def offer(self):
        a = self.facts
        return {"number": self.number, "digest": self.digest,
                "attestation": a and {k: a[k] for k in ("check", "computer", "digest", "repository", "account")}}

    def uses(self): return [Package(base64.b64decode(z)) for z in self.bundle["used"].values()]

    def mathlib(self): return self.bundle.get("mathlib")

    def ais(self): return [one_line(x, 80) for x in self.bundle["declared"].get("ais", [])]

    def wrote(self, name):
        """The AIs that are said to have written this declaration. A file from an older check says it only for the whole project."""
        return [one_line(x, 80) for x in self.bundle["written"].get(name, [])] if "written" in self.bundle else self.ais()

    def helped(self): return f". Its author made it with an AI: {', '.join(self.ais())}" if self.ais() else ""

    def by(self): return f"{one_line(self.bundle['called'])} (number {self.number}, GitHub account {self.facts['owner'] if self.facts else 'unknown'})"


def one_line(t, most=300):
    """Somebody else's words, fit to print: no line breaks and no control characters."""
    return " ".join("".join(c if c.isprintable() else " " for c in str(t)).split())[:most]


def sound(raw):
    """A bundle whose parts have the shape they should have, whoever wrote it."""
    try: b = json.loads(raw)
    except ValueError: raise Problem("the published file can't be read")
    texts = lambda d: isinstance(d, dict) and all(isinstance(v, str) for v in d.values())
    ok = isinstance(b, dict) and b.get("format") == FORMAT and all(isinstance(b.get(k), str) for k in ("project", "number", "called", "lean", "data")) \
        and all(texts(b.get(k)) for k in ("words", "challenges", "wrong", "used")) and isinstance(b.get("declared"), dict) and isinstance(b.get("listing", []), list) \
        and isinstance(b.get("written", {}), dict) and all(isinstance(v, list) and all(isinstance(x, str) for x in v) for v in b.get("written", {}).values())
    if not ok: raise Problem("the published file has another form than this version of the tool knows. Update the tool")
    if (m := b.get("mathlib")) is not None:
        if not (isinstance(m, dict) and isinstance(m.get("rev"), str) and isinstance(m.get("modules"), list) and m["modules"] and all(isinstance(x, str) and base.MODULE.fullmatch(x) for x in m["modules"])): raise Problem("the published file doesn't say properly what it uses of Mathlib")
        if m["rev"] != base.REV: raise Problem(f"{b['project']} is built on another Mathlib than {base.VERSION}, the one this version of the tool uses")
    if not KEY.fullmatch(f"{b['project']}_{b['number']}") or b["project"] == "Used": raise Problem("the published file has no proper name and number")
    if any(not KEY.fullmatch(k) for k in b["used"]): raise Problem("the published file uses something without a proper name and number")
    return b


def attested(attestation):
    """What GitHub signed, or None if the signature isn't valid. Which signer counts is decided in Lean."""
    from sigstore.models import Bundle
    from sigstore.verify import policy
    try:
        b = Bundle.from_json(attestation)
        _, payload = verifier().verify_dsse(b, policy.OIDCIssuerV2("https://token.actions.githubusercontent.com"))
        said = {e.oid.dotted_string: e.value.value for e in b.signing_certificate.extensions if e.oid.dotted_string.startswith("1.3.6.1.4.1.57264.1.")}
        def of(n):      # a short text in DER: its kind, its length, itself
            v = said[f"1.3.6.1.4.1.57264.1.{n}"]
            return v[2 + (v[1] & 127 if v[1] > 127 else 0):].decode()
        subject, = json.loads(payload)["subject"]
        return {"check": f"{of(9).split('@')[0]}@{of(10)}", "computer": of(11), "digest": subject["digest"].get("sha256", ""), "repository": of(15), "account": of(17),
                "at": of(12).removeprefix(HUB), "commit": of(13), "owner": of(16).removeprefix(HUB)}
    except Exception: return None      # whatever is wrong with it, it is no signature


@functools.lru_cache(maxsize=None)
def verifier():
    import logging
    from sigstore.verify import Verifier
    logging.getLogger("sigstore").setLevel(logging.ERROR)      # it warns that it stays offline, which is what is asked of it
    return Verifier.production(offline=True)      # the keys come with the package, so nobody is asked and nobody is told


# ---------------------------------------------------------------- what this project uses

def notes(p):
    """used/packages.json: whose work the person allowed, and what was last heard of each file."""
    try: n = json.loads((p.root / "used" / "packages.json").read_text(encoding="utf-8"))
    except FileNotFoundError: n = {}
    except ValueError: raise Problem("used/packages.json can't be read. Take it back from Git, or use the projects again")
    return {"people": n.get("people", {}), "news": n.get("news", {})}


def policy(p, blocked, more=()):
    people = notes(p)["people"]
    return {"checks": CHECKS, "blocked": blocked, "accounts": [[n, x["account"]] for n, x in people.items()], "allowed": [*people, *more]}


@functools.lru_cache(maxsize=None)
def opened(data): return Package(data)


def used(p):
    """The published files this project uses, by key, each checked again: its signature, and that the Lean files made from it are untouched."""
    out, there = {}, sorted((p.root / "used").glob("*.zip"))
    lean = {f.stem for f in (p.root / "Used").rglob("*.lean")}
    if extra := sorted(lean - {f.stem for f in there} - {"Kept"}): raise Problem(f"Used/{extra[0]}.lean was not written by `organum use`. Files there are only for other people's work: move yours elsewhere")
    if not there: return out
    for f in there:
        k = opened(f.read_bytes())
        if k.key != f.stem: raise Problem(f"used/{f.name} holds {k.key}. Take it out")
        out[k.key] = k
    for k, (_, no) in zip(out.values(), shared(policy=policy(p, []), offers=[k.offer() for k in out.values()])["unused"]):      # the blocklist was read when it came in
        if no: raise Problem(f"used/{k.key}.zip can't be used: {no}")
        for f, text in files(k).items():
            if not (p.root / f).is_file() or (p.root / f).read_text(encoding="utf-8") != text: raise Problem(f"{f} is not what {k.key} says. Write it again: organum use {k.facts['at']}")
    return out


def files(k):
    """The files that make a package part of a project."""
    needs = "".join(f"import {m}\n" for m in (k.mathlib() or {"modules": []})["modules"]) + "".join(f"import Used.{n}\n" for n in sorted(k.bundle["used"]))
    return {"Used/Kept.lean": (HERE / "Kept.lean").read_text(encoding="utf-8"), f"used/{k.key}.data": k.bundle["data"],
            f"Used/{k.key}.lean": f"import Organum.Core\nimport Used.Kept\n{needs}\n/-! {k.project}, published in {k.facts['at'] if k.facts else 'a repository'}. Written by `organum use`; don't edit it.\nThe data: {digest(k.bundle['data'].encode())} -/\n\n"
                                  f'keep_declarations Organum.{k.key} from "used/{k.key}.data"\n\nnamespace Organum.{k.key}      -- so that `open {k.key}` works\nend Organum.{k.key}\n'}


def install(root, packages):
    for k in packages:
        for f, text in files(k).items(): write(root / f, text)
    lake = root / "lakefile.toml"
    if not lake.is_file(): raise Problem("this project has no lakefile.toml, so the tool can't add what others published. Projects of `organum new` have one")
    text = lake.read_text(encoding="utf-8")
    if not re.search(r'(?m)^name\s*=\s*"Used"', text):
        text = re.sub(r'(?m)^(defaultTargets\s*=\s*\[(?!\s*"Used"\]).*?)\]', r'\1, "Used"]', text)      # so that it is built with the project
        write(lake, text.rstrip() + '\n\n[[lean_lib]]      # what other people published, see `organum use`\nname = "Used"\nglobs = ["Used.+"]\n')


def asked(p):
    """The challenges in what this project uses, each as its author certified it. They can't have changed since: the file is signed."""
    return {n: {"says": one_line(k.bundle["words"].get(n, "")), "certified": f"{one_line(c)}, in {k.project} by {k.by()}", "by": one_line(k.bundle["called"]), "doubt": "by an AI" in c,
                "module": f"Used.{k.key}", "beside": [d["name"] for d in k.bundle["listing"]]} for k in used(p).values() for n, c in k.bundle["challenges"].items()}


def standing(p, records):
    """Of these records, those of other people that no longer stand, each with why, and those whose source is gone, each with where it was."""
    here, news = used(p), notes(p)["news"]
    theirs = [r for r in records if (m := re.match(r"Organum\.([A-Z]\w*_\d{10})\.", r)) and m[1] in here]
    if not theirs: return {}, {}
    items, why, at = [], {}, {}
    for key, k in here.items():
        n = news.get(key, {})
        for d in k.bundle["listing"]:
            if d["kind"] != "record": continue
            wrong = {**k.bundle["wrong"], **n.get("wrong", {})}.get(d["name"])
            why[d["name"]] = "Organum blocks where it was published" if n.get("blocked") else f"its author said it is wrong: {one_line(wrong)}" if wrong else "it isn't there"
            at[d["name"]] = k.facts["at"]
            items.append({"name": d["name"], "owner": k.number, "on": [], "wrong": wrong, "withdrawn": False, "blocked": bool(n.get("blocked")), "gone": bool(n.get("gone"))})
    said = shared(library={"items": items, "notices": [], "admins": []}, rests=theirs)
    return {r: why.get(r, "it isn't there") for r in said["fallen"]}, {r: at[r] for r in said["gone"] if r not in said["fallen"]}


def heed(p):
    """Read the blocklist again for what is in use already, since a block must reach the copies people have. Says so if it can't be read."""
    here = used(p)
    if not here: return []
    listed, n = blocklist(), notes(p)
    if listed is None: return ["! The blocklist can't be read now, so work that was blocked lately may still count here. Check again when you're online"]
    for key, k in here.items():
        news = n["news"].setdefault(key, {})
        news.pop("blocked", None)
        if k.facts["repository"] in listed: news["blocked"] = True
    keep(p, n)
    return []


def keep(p, n):
    f, text = p.root / "used" / "packages.json", json.dumps(n, indent=1, ensure_ascii=False) + "\n"
    if not f.is_file() or f.read_text(encoding="utf-8") != text: write(f, text)


# ---------------------------------------------------------------- making a file to publish: on GitHub, first the author's project, then without it

def names(p):
    """The names of a project's declarations as others see them."""
    return lambda n: re.sub(rf"^Organum\.{re.escape(p.name)}(?=\.|$)", f"Organum.{p.name}_{p.submitter}", n)


def renamed(data, project, number):
    """The same declarations, with Organum.Ponds as Organum.Ponds_4827105936, so that two projects of one name can be used together."""
    texts, out = {}, []
    for line in data.splitlines():
        if line.startswith('{"in":') or '"str":{' in line:
            d = json.loads(line)
            if "in" in d and "str" in d:
                texts[d["in"]] = d["str"]["str"]
                if d["str"]["str"] == project and texts.get(d["str"]["pre"]) == "Organum":
                    d["str"]["str"] = f"{project}_{number}"
                    line = json.dumps(d, ensure_ascii=False, separators=(",", ":"))
        out.append(line)
    return "\n".join(out) + "\n"


def publication(p):
    try: return json.loads((p.root / "publication.json").read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError): raise Problem("there is no publication.json, where the author says what they publish and under which licence. `organum publish` writes it")


def make(p):
    """The project as a bundle. Its last check must have passed on these very files."""
    from . import challenges as chal
    try: last = json.loads(p.last_check.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError): raise Problem("run `organum check` first")
    if not last["passed"] or last["files"] != files_hash(p): raise Problem("the project didn't pass a check as it is now. Run `organum check`")
    if (p.root / "lean-toolchain").read_text(encoding="utf-8").strip() != toolchain(): raise Problem(f"this version of Organum publishes only projects on {toolchain()}. Put that in lean-toolchain")
    out = run(["lake", "env", "lean", "--run", str(HERE / "Pack.lean"), *p.modules()], p.root)
    if out.returncode: raise Problem("could not read the built files:\n" + (out.stderr + out.stdout).strip()[-800:])
    to, retracted, of = names(p), rec.notes(p, "retractions"), base.imports(f.read_text(encoding="utf-8") for f in p.modules().values())
    if of and not p.mathlib: raise Problem("the project imports Mathlib. Say so with `mathlib = true` in organum.toml")
    own = [r for r in last["records"] if r["name"].startswith(f"Organum.{p.name}.")]
    return {"format": FORMAT, "project": p.name, "number": p.submitter, "called": p.who, "lean": toolchain(), "declared": publication(p)["declared"], **({"mathlib": {"rev": base.REV, "modules": of}} if of else {}),
            "words": {to(d["name"]): d["doc"] for d in [*last["claims"], *own, *last["words"]]},
            "challenges": {to(n): chal.certifier(c) for n, c in chal.saved(p).items()},
            "written": {to(n): ais for n, ais in last["written"].items()},
            "wrong": {to(r["name"]): retracted[r["id"]]["reason"] for r in own if r["id"] in retracted},
            "used": {k: base64.b64encode(u.zip).decode() for k, u in used(p).items()}, "data": renamed(out.stdout, p.name, p.submitter)}


def inspect(raw, blocked, checks=()):
    """The bundle with its `listing`, once everything in it was read again without running anything of its author's. Raises why it may
    not be published."""
    b, errors, listing, certificates = sound(raw), [], [], []
    b.pop("listing", None)
    key, inside = f"{b['project']}_{b['number']}", {}
    if b["lean"] != toolchain(): errors.append(f"it was made with {one_line(b['lean'])}, not {toolchain()}")
    def gather(bundle):
        for name, z in bundle["used"].items():
            k = Package(base64.b64decode(z))
            if k.key != name: errors.append(f"{name} holds {k.key}")
            if inside.setdefault(k.key, k).digest != k.digest: errors.append(f"it uses two versions of {k.key}")
            gather(k.bundle)
    gather(b)
    if inside:
        rule = {"checks": [*CHECKS, *checks], "blocked": blocked, "accounts": [], "allowed": []}
        errors += [f"{k.key}, which it uses: {no}" for k, (no, _) in zip(inside.values(), shared(policy=rule, offers=[k.offer() for k in inside.values()])["unused"]) if no]
    if not errors:
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
            d = Path(d).resolve()
            write(d / "lean-toolchain", toolchain() + "\n")
            write(d / "lakefile.toml", f'name = "inspected"\ndefaultTargets = ["Used"]\n\n[[require]]\nname = "organum"\npath = {json.dumps(organum().as_posix())}\n')
            this = Package.__new__(Package); this.bundle, this.key, this.project, this.facts = b, key, b["project"], None
            install(d, [*inside.values(), this])
            if any(k.mathlib() for k in [*inside.values(), this]): base.ready(d)
            try: build(d)
            except Problem as e: errors.append("Lean does not accept it: " + str(e)[-600:])
            else:
                write(d / "names", "\n".join(b["words"]) + "\n")
                out = run(["lake", "env", "lean", "--run", str(HERE / "Listed.lean"), f"Used.{key}", "names"], d)
                if out.returncode: raise Problem("could not read it:\n" + (out.stderr + out.stdout)[-800:])
                *listing, last = [json.loads(l) for l in out.stdout.splitlines() if l.startswith("{")]
                certificates = last["certificates"]
                if not listing: errors.append("there is nothing in it")
    no = shared(publication={"number": b["number"], "errors": errors, "certificates": certificates, "intakes": [d["intake"] for d in listing if "intake" in d],
                             "declared": b["declared"] or None})["unpublished"]
    if no: raise Problem(f"Organum doesn't publish it: {no}")
    return json.dumps({**b, "listing": listing}, ensure_ascii=False).encode()


def main(args):
    """For the workflow on GitHub: `python -m organum.share make OUT`, in the project; `python -m organum.share inspect IN OUT COMMIT`, anywhere."""
    from .project import Project, find_lean
    find_lean()
    if args[0] == "make": Path(args[1]).write_text(json.dumps(make(Project()), ensure_ascii=False), encoding="utf-8")
    elif args[0] == "inspect":
        raw = inspect(Path(args[1]).read_bytes(), blocklist(), [f"{WORKFLOW}@{args[3]}"] if args[3:] else ())      # the commit of the workflow that runs this
        Path(args[2]).write_bytes(raw)
        print(digest(raw))


# ---------------------------------------------------------------- what the person does

ASKED = [("mayShare", "May you share everything in it, so nobody else's work or data without their permission"),
         ("noIndividuals", "Is it free of records about individual people, also without their names"),
         ("noClosedTopics", "Does it stay out of the closed topics: weapons, and biology or chemistry that could do serious harm")]
CALLER = f"""name: Publish
# Organum's own check, on GitHub's computers. It runs only for a version that `organum publish` made.
on:
  push:
    tags: ["{TAG}*"]
permissions: {{}}
jobs:
  organum:
    uses: {CHECKS[-1].removeprefix(HUB)}
    permissions:
      contents: write        # to put the checked file beside the version
      id-token: write        # to sign that it passed
      attestations: write
"""


def repository(p):
    """OWNER/NAME of the project's home on GitHub."""
    out = run(["git", "remote", "get-url", "origin"], p.root)
    m = re.search(r"github\.com[:/]([\w.-]+/[\w.-]+?)(?:\.git)?/?$", out.stdout.strip())
    if out.returncode or not m or run(["git", "rev-parse", "HEAD"], p.root).returncode or Path(git(p, "rev-parse", "--show-toplevel")).resolve() != p.root:
        raise Problem("this project is not on GitHub yet. In VS Code: open its folder, then Source Control > Publish Branch > public repository. Then run this again.\n"
                      "In a terminal: make an empty public repository at https://github.com/new, then\n"
                      "  git init -b main; git add -A; git commit -m \"Start\"\n  git remote add origin https://github.com/YOU/NAME; git push -u origin main")
    return m[1]


def git(p, *a):
    out = run(["git", *a], p.root)
    if out.returncode: raise Problem(f"`git {a[0]}` failed: {(out.stderr or out.stdout).strip()[-400:]}")
    return out.stdout.strip()


def publish(p, ask, yes):
    """Ask what the author must say, then send this version to their own repository, where Organum's check runs. `ask` puts a question,
    `yes` one that is answered with yes."""
    if not KEY.fullmatch(f"{p.name}_{p.submitter}"): raise Problem("organum.toml: `submitter` must be a number in Organum. `organum show me` shows yours")
    at = repository(p)
    written = {"publication.json", ".github/workflows/publish.yml"}
    status = [l[3:].strip('"') for l in git(p, "status", "--porcelain", "-uall").splitlines()]
    if left := [f for f in status if f not in written]: raise Problem(f"commit your work first, so that people can find what you publish: {', '.join(left[:8])}" + (f" and {len(left) - 8} more" if len(left) > 8 else ""))
    before = publication(p) if (p.root / "publication.json").is_file() else {"version": 0, "declared": {}}
    version = max([before["version"], *(versions(at) or [])]) + 1
    known = json.loads(p.last_check.read_text(encoding="utf-8")) if p.last_check.is_file() else None
    if not known or not known["passed"] or known["files"] != files_hash(p): raise Problem("the project didn't pass a check as it is now. Run `organum check`")
    print(f"This publishes {p.name}, version {version}, as {p.who}, number {p.submitter}, from {HUB}{at}:\n  {len(known['claims'])} claims, {len(known['records'])} records, {len(known['challenges'])} challenges\n"
          "* Everybody can read, copy and use it. You can publish corrections, or delete it, but copies that others made stay.\n"
          "* GitHub signs that it passed Organum's check. That signature stays in a public log for good: it holds the repository's name, your account and a\n"
          "  fingerprint, not your data, and it stays when you delete everything else.\n"
          "* You answer for what you publish. What Organum refuses is in the guide, under \"Publish\".\n")
    licence = ask("The licence others may use it under", before["declared"].get("licence") or "CC-BY-4.0")
    said = {"licence": licence, **{k: yes(q) for k, q in ASKED}}
    from . import trust      # which uses this file
    known = before["declared"].get("ais") or list(dict.fromkeys([*(a for m in p.modules() for a in trust.helped(p, m)), *(a for ais in known.get("written", {}).values() for a in ais), *(r["read_by"] for r in p.records if r.get("read_by"))]))
    helped = ask("Did an AI help to make it? Its name, or no. Both are fine, and readers will see it", ", ".join(known) or None)
    if not helped: raise Problem("nothing was published: name the AI that helped, or say no")
    said["ais"] = [] if helped.lower() in ("no", "none") else [x.strip() for x in helped.split(",") if x.strip()]
    no = shared(publication={"number": p.submitter, "errors": [], "certificates": [], "intakes": [], "declared": said})["unpublished"]
    if no: raise Problem(f"nothing was published: {no}")
    if not yes(f"Publish it now in {at}"): raise Problem("nothing was published")
    write(p.root / "publication.json", json.dumps({"version": version, "declared": said, "by": p.submitter}, indent=1, ensure_ascii=False) + "\n")
    write(p.root / ".github" / "workflows" / "publish.yml", CALLER)
    git(p, "add", *sorted(written)); git(p, "commit", "-qm", f"Publish version {version}", "--", *sorted(written))
    git(p, "tag", f"{TAG}{version}")
    git(p, "push", "origin", "HEAD", f"{TAG}{version}")
    print(f"✓ version {version} is sent. The check takes a few minutes: {HUB}{at}/actions\n"
          f"  To be found by others, give the repository the label `organum`, once: {HUB}{at} > the wheel beside About > Topics.\n"
          f"  Once the check is green, anybody can use it: organum use {at}")


def described(k, words=(), answers=None):
    """What a package holds, for a person to read. The words are its author's. `answers`, if known, are the projects that answer each challenge."""
    b, out = k.bundle, []
    asks = {n for u in [k, *k.uses()] for n in u.bundle["challenges"]}
    for d in b["listing"]:
        kind = "challenge" if d["name"] in b["challenges"] else d["kind"]
        text = [f"  {kind} {d['name'].removeprefix(f'Organum.{k.key}.')}: {one_line(b['words'].get(d['name'], ''))}"]
        if d["kind"] != "record" and "written" in b and (ais := k.wrote(d["name"])): text.append(f"      written with {', '.join(ais)}")
        if kind == "claim": text.append(f"      {one_line(d['says']).replace(f'Organum.{k.key}.', '').replace('Organum.', '')}")
        if d.get("states") in asks: text.append(f"      answers {d['states'].removeprefix(f'Organum.{k.key}.').removeprefix('Organum.')}")
        if kind == "challenge":
            text.append(f"      {one_line(b['challenges'][d['name']])}")
            if answers is not None: text.append("      answered in " + ", ".join(sorted(answers[d["name"]])) if answers.get(d["name"]) else "      open: no answer published yet")
        if d["name"] in b["wrong"]: text.append(f"      ! its author says it is wrong: {one_line(b['wrong'][d['name']])}")
        if not words or any(w in " ".join([k.project, *text]).lower() for w in words): out.append((("challenge", "claim", "record", "word").index(kind), text))
    return [l for _, t in sorted(out, key=lambda x: x[0]) for l in t]


def use(p, at, yes):
    """Take the newest version of somebody's project in, after the person agreed to use work of that number."""
    m = re.fullmatch(rf"(?:{re.escape(HUB)})?([\w.-]+/[\w.-]+?)(?:\.git)?/?", at)
    if not m: raise Problem("say whose project: organum use OWNER/PROJECT, as in its address on GitHub. `organum find` lists some")
    k = newest(m[1])
    if not k: raise Problem(f"{m[1]} has not published anything that passed Organum's check")
    came = {k.key: k}
    def gather(k):
        for u in k.uses():
            if came.setdefault(u.key, u).digest != u.digest: raise Problem(f"{k.project} uses another version of {u.key} than you would")
            gather(u)
    gather(k)
    lean = (p.root / "lean-toolchain").read_text(encoding="utf-8").strip() if (p.root / "lean-toolchain").is_file() else toolchain()
    if k.bundle["lean"] != lean: raise Problem(f"{m[1]} was published with {one_line(k.bundle['lean'])}, and this project is on {lean}. Both must be on the same version of Lean: ask its author to publish it again, or change this project")
    if not p.mathlib and (on := [u.project for u in came.values() if u.mathlib()]): raise Problem(f"{', '.join(on)} builds on Mathlib, which this project doesn't have. To add it, put `mathlib = true` near the top of organum.toml, and run `organum check` once. It takes 8 GB of disk")
    mine = used(p)
    for key, u in mine.items():      # what stays must still find the versions it was made with
        if key not in came:
            for v in u.uses():
                if v.key in came and came[v.key].digest != v.digest: raise Problem(f"{u.project}, which you use, needs another version of {v.key}. Update {u.project} first: organum use {u.facts['at']}")
    offers, blocked = [u.offer() for u in came.values()], blocklist()
    doubts = shared(policy=policy(p, blocked), offers=offers)["unused"]
    for u, (doubt, _) in zip(came.values(), doubts):
        if doubt: raise Problem(f"{u.project} by {u.by()} can't be used: {doubt}")
    new = [u for u, (_, no) in zip(came.values(), doubts) if no]
    n = notes(p)
    for u in {u.number: u for u in new}.values():
        print(f"{u.project}, published in {HUB}{u.facts['at']} by {u.by()}{u.helped()}\n" + "\n".join(described(u)[:40]) + "\n"
              + (f"\n! {u.number} is your own number. Say yes only if this GitHub account is yours.\n" if u.number == p.submitter else "")
              + "\nOrganum's check passed on it: Lean accepts every proof. That doesn't show that its records are true.")
        if not yes(f"Use work of {one_line(u.bundle['called'])}, number {u.number}, in this project"): raise Problem("nothing was taken in")
        n["people"][u.number] = {"called": one_line(u.bundle["called"], 80), "account": u.facts["account"], "github": u.facts["owner"]}
    install(p.root, came.values())
    for u in came.values():
        (p.root / "used" / f"{u.key}.zip").write_bytes(u.zip)
        n["news"].pop(u.key, None)
    keep(p, n)
    build_used(p, came)
    print(f"✓ {k.project} is in this project, as it was at {k.facts['commit'][:10]}. Use it with `import Used.{k.key}`:\n" + "\n".join(described(k)[:40])
          + f"\n  Their names start with `Organum.{k.key}.`. Commit the folders used and Used with your work")


def build_used(p, keys):
    if p.mathlib: base.ready(p.root)
    out = run(["lake", "build", *(f"Used.{k}" for k in keys)], p.root)
    if out.returncode: raise Problem("Lean does not accept what was taken in:\n" + (out.stdout + out.stderr).strip()[-600:])


def refresh(p):
    """Ask again about everything in use: whether it is still there, what its author says is wrong now, and whether there is a newer version."""
    out, here, n = heed(p), used(p), notes(p)
    if not here: return ["This project uses nobody else's work. `organum find` shows what there is"]
    for key, k in here.items():
        at, news = k.facts["at"], {x: v for x, v in n["news"].get(key, {}).items() if x != "gone"}
        now = None if news.get("blocked") or versions(at) is None else newest(at)
        if not news.get("blocked") and not now: news["gone"] = True
        elif now and now.key == key and now.facts and now.facts["account"] == k.facts["account"]: news["wrong"] = now.bundle["wrong"]
        n["news"][key] = news
        out.append(f"{k.project} by {k.by()}: " + ("! Organum blocks where it was published. What rests on its records no longer stands" if news.get("blocked") else
                   f"its source is gone: {at} doesn't publish it any more. Your copy is signed, so it still counts" if news.get("gone") else
                   f"a newer version is there: organum use {at}" if now.digest != k.digest else "up to date"))
        out += [f"  ! {r.rsplit('.', 1)[-1]}: its author says it is wrong: {one_line(w)}" for r, w in news.get("wrong", {}).items()]
    keep(p, n)
    return out


def leave(p, key):
    """Take somebody's work out of the project again, by OWNER/PROJECT or by its name here. Returns the latter."""
    here = used(p)
    key = next((k.key for k in here.values() if k.facts["at"].lower() == key.lower()), key)
    if key not in here: raise Problem(f"this project doesn't use {key}. It uses: {', '.join(here) or 'nobody else'}")
    if by := [k.key for k in here.values() if key in k.bundle["used"]]: raise Problem(f"{', '.join(by)} needs it")
    if at := [f.relative_to(p.root).as_posix() for f in p.modules().values() if re.search(rf"(?m)^import Used\.{key}\s*$", f.read_text(encoding="utf-8"))]: raise Problem(f"{', '.join(at)} imports it. Take that out first")
    for f in (f"Used/{key}.lean", f"used/{key}.data", f"used/{key}.zip"): (p.root / f).unlink(missing_ok=True)
    return key


def opened_copy(at, mine, yes):
    """Somebody's project as it was when it passed the check, as a folder of one's own. Unlike `use`, this brings their files, which can run here."""
    m = re.fullmatch(rf"(?:{re.escape(HUB)})?([\w.-]+/[\w.-]+?)(?:\.git)?/?", at)
    if not m: raise Problem("say whose project: organum open OWNER/PROJECT, as in its address on GitHub")
    k = newest(m[1])
    if not k: raise Problem(f"{m[1]} has not published anything that passed Organum's check")
    if (blocked := blocklist()) is None: raise Problem("the blocklist could not be read, so nothing was opened. Try again later")
    if doubt := shared(policy={"checks": CHECKS, "blocked": blocked, "accounts": [], "allowed": []}, offers=[k.offer()])["unused"][0][0]: raise Problem(f"{m[1]} can't be opened: {doubt}")
    root = Path(k.project)
    if root.exists(): raise Problem(f"{root} exists here already. Go to another folder, or move it away")
    if (k.facts["owner"] or "").lower() != OURS:
        print(f"{k.project}, published in {HUB}{k.facts['at']} by {k.by()}{k.helped()}\n\n! Organum's check passed on its proofs. It doesn't look at whether its files are safe to run, and `organum check` runs them on this computer.\n"
              f"  To build on its results without running anything of theirs, take it into a project of yours: organum use {k.facts['at']}")
        if not yes(f"Open it, and trust {one_line(k.bundle['called'])} with that"): raise Problem("nothing was opened")
    number, called = mine()
    out = run(["git", "-c", "core.autocrlf=false", "clone", "-q", "--no-checkout", "-o", "source", HUB + k.facts["at"], str(root)], Path.cwd(), env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
    if out.returncode: raise Problem("could not copy it: " + out.stderr.strip()[-300:])
    out = run(["git", "-c", "core.autocrlf=false", "checkout", "-q", "-B", "main", k.facts["commit"]], root)
    if out.returncode: raise Problem(f"could not copy the version that passed ({k.facts['commit'][:10]}): " + out.stderr.strip()[-300:])
    toml = root / "organum.toml"
    if not toml.is_file(): raise Problem(f"{m[1]} has no organum.toml at its top, so it can't be opened as a project")
    top, *parts = re.split(r"(?m)^(?=\[)", toml.read_text(encoding="utf-8"))
    top = re.sub(r"(?m)^(submitter|called|opened)\s*=.*\n", "", top).rstrip() + f"\nopened = {json.dumps(k.number)}\nsubmitter = {json.dumps(number)}\ncalled = {json.dumps(called, ensure_ascii=False)}\n\n"
    theirs = f'{json.dumps(k.number)} = {json.dumps(one_line(k.bundle["called"], 80), ensure_ascii=False)}\n'
    parts = [x.replace("[[records]]", f'[[records]]\nsubmitter = "{k.number}"', 1) if x.startswith("[[records]]") and not re.search(r"(?m)^submitter\s*=", x) else
             x.replace("[people]\n", "[people]\n" + theirs, 1) if x.startswith("[people]\n") else x for x in parts]
    if not any(x.startswith("[people]\n") for x in parts): parts.append(("" if not parts or parts[-1].endswith("\n\n") else "\n") + "[people]\n" + theirs)
    write(toml, top + "".join(parts))
    (root / "publication.json").unlink(missing_ok=True)      # what its author declared, which is not yours to say
    return root


def find(words, allowed, person, no_ai=False, own=None):
    """Lines about what is published and matches. A person sees everything that passed; an AI only work of numbers the person allowed,
    since anybody can write anything in a description. With `no_ai`, work that its author made with an AI is left out. `own` is a number whose work isn't shown."""
    names, total = search()
    blocked, out, hidden, left, passed = blocklist(), [], 0, 0, []
    if blocked is None: raise Problem("the blocklist could not be read, so nothing new is shown. Try again later")
    for at in names:
        try: k = newest(at)
        except Problem: k = None
        if not k or shared(policy={"checks": CHECKS, "blocked": blocked, "accounts": [[n, x["account"]] for n, x in allowed.items()], "allowed": []}, offers=[k.offer()])["unused"][0][0]: continue
        passed.append(k)
    answers, users = {}, {}
    for k in passed:
        for d in k.bundle["listing"]:
            if d.get("states"): answers.setdefault(d["states"], set()).add(k.facts["at"])
        for u in k.bundle["used"]: users.setdefault(u, set()).add(k.facts["at"])
    for k in passed:
        if k.number == own or not (lines := described(k, words, answers)): continue
        if not person and k.number not in allowed: hidden += 1; continue
        if no_ai and k.ais(): left += 1; continue
        out += [f"{k.project} by {k.by()}: organum use {k.facts['at']}", *([f"  made with an AI: {', '.join(k.ais())}"] if k.ais() else []), *([f"  used by {', '.join(sorted(users[k.key]))}"] if k.key in users else []), *lines[:12], *([f"  and {len(lines) - 12} lines more"] if len(lines) > 12 else [])]
    if left: out.append(f"{left} more made with an AI, left out")
    if hidden: out.append(f"{hidden} more {'project matches' if hidden == 1 else 'projects match'}, by people whose work isn't used here yet. A person can see them in a terminal: organum find")
    if total > len(names): out.append(f"These are from the {len(names)} projects that changed last, of {total}")
    return out or ["nothing published matches"]


# ---------------------------------------------------------------- the network

def fetch(url, most=LARGEST):
    """The bytes at an address."""
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "organum"}), timeout=60) as r: data = r.read(most + 1)
    except urllib.error.HTTPError as e:
        e.close()
        if e.code == 404: return None
        raise Problem(f"{urllib.parse.urlsplit(url).netloc} answered {e.code}" + (". It allows only so many searches a minute: wait one, then try again" if e.code in (403, 429) else ""))
    except OSError as e: raise Problem(f"could not reach {urllib.parse.urlsplit(url).netloc}: {getattr(e, 'reason', e)}")
    if len(data) > most: raise Problem("the published file is too large")
    return data


def blocklist():
    """The numbers of the repositories Organum blocks, or None if that can't be known now."""
    try: text = fetch(BLOCKLIST, 2**20)
    except Problem: return None
    return None if text is None else [w for l in text.decode().splitlines() if (w := l.split("#")[0].strip())]


def versions(at):
    """The numbers of the versions a repository published or tried to, the newest first; None if there is no such repository."""
    out = run(["git", "ls-remote", "--tags", HUB + at], HERE, env={**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "never"})
    if out.returncode:
        if re.search(r"not found|could not read Username|Authentication failed|terminal prompts disabled", out.stderr): return None
        raise Problem("could not ask GitHub: " + out.stderr.strip()[-200:])
    return sorted({int(n) for n in re.findall(rf"refs/tags/{TAG}([1-9]\d*)$", out.stdout, re.M)}, reverse=True)


def newest(at):
    """The newest version in a repository that passed the check, or None."""
    for n in (versions(at) or [])[:5]:      # one that didn't pass has no file
        if data := fetch(f"{HUB}{at}/releases/download/{TAG}{n}/organum.zip"): return Package(data)
    return None


def search(most=100):
    """The repositories that carry the label `organum`, last changed first, and how many there are."""
    found = json.loads(fetch(f"https://api.github.com/search/repositories?q=topic:organum+fork:true&sort=updated&per_page={most}"))
    return [r["full_name"] for r in found["items"]], found["total_count"]


if __name__ == "__main__":
    import sys
    try: main(sys.argv[1:])
    except Problem as e: print(f"✗ {e}", file=sys.stderr); sys.exit(1)
