"""Publishing a project in its author's own repository, and using what others published. This part only moves files and collects
facts. What may be published, what may be used and what no longer stands is decided in Lean (Organum/PlatformShared.lean).

A published project is one file, NAME_TAG.zip:
  entry.json        every declaration as plain data, and what its author says about it. It is made on the author's computer
  entry.sig         the author's signature on exactly those bytes (keys.py)
  check.json        what Organum's own check read in it, with the fingerprint of entry.json
  attestation.json  GitHub's signature that this check ran and gave check.json
  signatures.json   what people state about its entries, each signed by them (signatures.py). It can grow, and the entries stay the same
  used/KEY/         the same files of each project it is built on, directly or not, each once. entry.json names them by fingerprint
Nothing of its author ever runs here: Lean's kernel reads the data."""

import functools
import hashlib
import io
import json
import os
import re
import tempfile
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

from . import base, keys, prints, sources
from . import records as rec
from . import signatures as sig
from .platform import files_hash, organum, shared
from .project import HERE, Problem, build, run, script, write

HUB = "https://github.com/"
# Organum's own check, by the exact commits of the versions that count. Whatever name one is called by, a commit's content can't change.
WORKFLOW = HUB + "organum-lean/organum-tool/.github/workflows/check-and-attest.yml"
CHECKS = [f"{WORKFLOW}@{c}" for c in ("f4b42a4efe46d58a430f7ca539d4871c981ae3e4",)]
FAULTY = {
    "called": "the list that comes with this version of the tool",
    "address": HUB + "organum-lean/organum-tool",
    "day": "2026-12-31",
    "versions": [],
}  # versions of Lean that are known to be faulty, each as {"version", "why", "source"}
BLOCKLIST = "https://raw.githubusercontent.com/organum-lean/organum-tool/main/blocklist.txt"
OURS = "organum-lean"  # the account of Organum's own projects
LARGEST = 100 * 2**20  # bytes, of a published file once unpacked
STANDARD, TAG = (
    "0.2",
    "organum-",
)  # the version of the rules that a published file follows, and what the names of versions start with
PARTS = ("entry.json", "entry.sig", "check.json", "attestation.json", "signatures.json")
KEY = re.compile(r"([A-Z]\w*)_([0-9a-f]{32})", re.ASCII)
MADE = "published/organum.zip"  # where the author's computer puts the signed file


def chosen():
    """Whose check and whose blocklist count on this computer: Organum's own, unless the person says otherwise in checks.toml, beside me.toml."""
    return choices()[:2]


def faulty():
    """The versions of Lean that are known to be faulty: those that the tool names, and those that this person does, who may write only the number."""
    return [
        "leanprover/lean4:v" + x.rsplit(":", 1)[-1].removeprefix("v")
        if x.rsplit(":", 1)[0] in (x, "leanprover/lean4")
        else x
        for x in [*(v["version"] for v in FAULTY["versions"]), *choices()[2]]
    ]


def faulty_list():
    """Which list of faulty versions a verdict went by."""
    return {
        **{k: FAULTY.get(k, "") for k in ("called", "address", "day")},
        **({"also": choices()[2]} if choices()[2] else {}),
    }


def choices():
    from .me import settings

    f = settings().with_name("checks.toml")
    if not f.is_file():
        return CHECKS, BLOCKLIST, []
    try:
        t = tomllib.loads(f.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        raise Problem(f"{f}: {e}")
    checks, listed, bad = (
        t.get("checks", CHECKS),
        t.get("blocklist", BLOCKLIST),
        t.get("faulty", []),
    )
    if not (isinstance(bad, list) and all(isinstance(x, str) for x in bad)):
        raise Problem(f'{f}: `faulty` names versions of Lean, such as faulty = ["4.0.0"]')
    if (
        set(t) - {"checks", "blocklist", "faulty"}
        or not (
            isinstance(checks, list)
            and checks
            and all(
                isinstance(c, str) and re.fullmatch(r"https://github\.com/[\w./-]+@[0-9a-f]{40}", c)
                for c in checks
            )
        )
        or not (isinstance(listed, str) and listed.startswith("https://"))
    ):
        raise Problem(
            f'{f} says whose check and whose blocklist count: checks = ["https://github.com/OWNER/REPOSITORY/.github/workflows/FILE.yml@FULL_COMMIT"], blocklist = "https://..."'
        )
    return checks, listed, bad


def toolchain():
    return (HERE / "core" / "lean-toolchain").read_text(encoding="utf-8").strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------- one published file


class Package:
    """A published file, read, or its parts. `facts` are what its signature says, or None. `inside` are the files it is built on."""

    def __init__(self, data):
        self.inside, theirs = {}, {}
        if isinstance(data, dict):
            self.parts = data
        else:
            try:
                with zipfile.ZipFile(io.BytesIO(data)) as z:
                    if sum(i.file_size for i in z.infolist()) > LARGEST:
                        raise Problem("the published file is too large")
                    there = {*z.namelist()}
                    self.parts = {n: z.read(n) for n in PARTS if n in there}
                    for n in there:
                        if (m := re.fullmatch(r"used/([^/]+)/([^/]+)", n)) and m[2] in PARTS:
                            theirs.setdefault(m[1], {})[m[2]] = z.read(n)
            except (zipfile.BadZipFile, KeyError, EOFError, OSError):
                raise Problem("this is not a file that somebody published with Organum")
        if "entry.json" not in self.parts:
            raise Problem("this is not a file that somebody published with Organum")
        part = lambda n: self.parts.get(n, b"")
        self.raw, self.signature, checked, attestation = (
            part("entry.json"),
            part("entry.sig").decode("ascii", "replace"),
            part("check.json"),
            part("attestation.json"),
        )
        self.bundle, self.digest = sound(self.raw), digest(self.raw)
        self.project, self.maker = self.bundle["project"], self.bundle["maker"]
        self.tag, self.keys, self.key = (
            self.maker["tag"],
            self.maker["keys"],
            f"{self.project}_{self.maker['tag']}",
        )
        self.unsigned = unsigned(self.bundle, self.raw, self.signature)
        self.listing, self.sources, self.signed = [], {}, sig.sound(part("signatures.json"))
        self.facts = attested(attestation) if attestation else None
        if self.facts:  # GitHub signed check.json, and that names the file it is about
            c = read_check(checked) if digest(checked) == self.facts["digest"] else None
            self.facts["digest"], self.listing, self.sources = (
                (c["entry"], c["listing"], c["sources"]) if c else ("", [], {})
            )
        self.inside = {n: Package(x) for n, x in theirs.items()}
        for n, u in self.inside.items():
            if u.key != n:
                raise Problem(f"{one_line(n)} holds {u.key}")
            u.inside = self.inside

    def offer(self):
        a = self.facts
        return {
            "tag": self.tag,
            "digest": self.digest,
            "signed": not self.unsigned,
            "keys": [] if self.unsigned else keys.told(self.keys),
            "attestation": a
            and {k: a[k] for k in ("check", "computer", "digest", "repository", "time")},
        }

    def uses(self):
        return [self.inside[n] for n in self.bundle["used"]]

    def incomplete(self):
        """Why the files that came with it aren't exactly those it is built on, or None. Each one's signed part names them by fingerprint."""
        if extra := {*self.inside} - {*self.bundle["used"]}:
            return f"{one_line(min(extra))} came with it, and it doesn't say that it uses that"
        return next(
            filter(None, (lacks(k, self.inside) for k in [self, *self.inside.values()])), None
        )

    def alone(self):
        return zipped(self.parts)

    def mathlib(self):
        return self.bundle.get("mathlib")

    def ais(self):
        return [one_line(x, 80) for x in self.bundle["declared"].get("ais", [])]

    def wrote(self, name):
        """The AIs that are said to have written this declaration."""
        return [one_line(x, 80) for x in self.bundle["written"].get(name, [])]

    def helped(self):
        return f". Its author made it with an AI: {', '.join(self.ais())}" if self.ais() else ""

    def called(self, most=300):
        return one_line(self.maker["called"], most)

    def by(self):
        return f"{self.called()} (tag {self.tag}, GitHub account {self.facts['owner'] if self.facts else 'unknown'})"

    def certified(self, name):
        """Who certified a challenge first, as the author of this file says it."""
        from .challenges import certifier  # which is above this file

        return one_line(certifier(self.bundle["challenges"][name]))

    def certifications(self, name):
        c = self.bundle["challenges"][name]
        return [
            {"challenge": name, **{k: v for k, v in x.items() if k != "also"}}
            for x in (c, *c.get("also", []))
        ]

    def compared(self, name):
        """What Organum's check found when it compared a record with its source, in words, or None."""
        return one_line(self.sources[name]["says"]) if name in self.sources else None

    def stated(self, name, known=(), names=None):
        """What people signed about one of its entries, a line each."""
        e = self.bundle["records"].get(name) or self.bundle["challenges"].get(name)
        return (
            sig.about(sig.standing(self.signed, known), e["fingerprint"], self.tag, names)
            if e
            else []
        )

    def why_wrong(self):
        return {n: w["reason"] or "it is not known why" for n, w in self.bundle["wrong"].items()}


def lacks(k, there):
    """What this package is built on and isn't there in that very version, or None."""
    for n, d in k.bundle["used"].items():
        if n not in there:
            return f"{k.key} uses {n}, which isn't there"
        if there[n].digest != d:
            return f"{k.key} uses another version of {n}"


def together(packages):
    return {f"used/{u.key}/{n}": x for u in packages for n, x in u.parts.items()}


def one_line(t, most=300):
    """Somebody else's words, fit to print: no line breaks and no control characters."""
    return " ".join("".join(c if c.isprintable() else " " for c in str(t)).split())[:most]


def is_text(*xs):
    return all(isinstance(x, str) for x in xs)


def sound(raw):
    """What an author made, if its parts have the shape they should have, whoever wrote it."""
    try:
        b = json.loads(raw)
    except (ValueError, RecursionError):
        raise Problem("the published file can't be read")
    if not isinstance(b, dict) or b.get("standard") != STANDARD:
        raise Problem(
            f"the published file follows version {one_line(b.get('standard', 'unknown') if isinstance(b, dict) else 'unknown', 20)} of the rules, and this version of the tool knows {STANDARD}. Update the tool, or ask its author to publish it again"
        )
    group = lambda k, what: isinstance(b.get(k), dict) and all(what(v) for v in b[k].values())
    has = lambda v, *ks: isinstance(v, dict) and is_text(*(v.get(k) for k in ks))

    def certification(c):
        e = c.get("entered") if isinstance(c, dict) else None
        return (
            has(c, "who", "by", "when", "fingerprint")
            and isinstance(c.get("ai"), bool)
            and has(c.get("checker"), "name", "version")
            and isinstance(c.get("limits"), (dict, type(None)))
            and (e is None or has(e, "by", "when", "evidence") and isinstance(e.get("ai"), bool))
            and (c.get("explained") is None or has(c["explained"], "by", "says"))
            and (c.get("wrong") is None or has(c["wrong"], "reason", "who", "by", "when"))
            and isinstance(c.get("also", []), list)
            and all("also" not in x and certification(x) for x in c.get("also", []))
        )

    files = lambda l: isinstance(l, list) and all(has(f, "file", "fingerprint") for f in l)

    def run_(r):
        return (
            has(r, "command", "language", "version", "output", "who", "day")
            and files(r.get("code"))
            and files(r.get("inputs"))
        )

    ok = (
        is_text(b.get("project"), b.get("data"))
        and has(b.get("maker"), "tag", "called")
        and has(b.get("checker"), "name", "version")
        and isinstance(b.get("declared"), dict)
        and isinstance(b["declared"].get("ais", []), list)
        and group("words", is_text)
        and group("used", is_text)
        and group("challenges", certification)
        and group(
            "wrong",
            lambda w: (
                has(w, "record", "reason", "who", "day")
                and isinstance(w.get("replacement"), (str, type(None)))
            ),
        )
        and group(
            "records",
            lambda r: (
                has(r, "fingerprint")
                and (r.get("run") is None or run_(r["run"]))
                and isinstance(r.get("made"), (dict, type(None)))
            ),
        )
        and group("written", lambda v: isinstance(v, list) and is_text(*v))
        and isinstance(b.get("connectors"), list)
    )
    if not ok:
        raise Problem("the published file doesn't have the form that these rules describe")
    if b["connectors"]:
        raise Problem(
            "the published file has results from another language, through a connector. This version of the tool knows no connector yet"
        )
    if b["checker"]["name"] != "Lean":
        raise Problem(
            f"the published file is for another proof checker than Lean: {one_line(b['checker']['name'], 40)}"
        )
    if (m := b.get("mathlib")) is not None:
        if not (
            isinstance(m, dict)
            and isinstance(m.get("rev"), str)
            and isinstance(m.get("modules"), list)
            and m["modules"]
            and all(isinstance(x, str) and base.MODULE.fullmatch(x) for x in m["modules"])
        ):
            raise Problem("the published file doesn't say properly what it uses of Mathlib")
        if m["rev"] != base.REV:
            raise Problem(
                f"{b['project']} is built on another Mathlib than {base.VERSION}, the one this version of the tool uses"
            )
    if not KEY.fullmatch(f"{b['project']}_{b['maker']['tag']}") or b["project"] == "Used":
        raise Problem("the published file has no proper name and tag")
    if any(not KEY.fullmatch(k) for k in b["used"]):
        raise Problem("the published file uses something without a proper name and tag")
    return b


def unsigned(b, raw, signature):
    """Why a file doesn't show that its maker made it, or None if it does."""
    chain = b["maker"].get("keys")
    return keys.doubt(b["maker"]["tag"], chain) or (
        None
        if keys.verified(chain[-1]["key"], raw, keys.ENTRY, signature)
        else "its maker's signature is missing or isn't on this very file"
    )


def read_check(raw):
    """What the check wrote, or None if it isn't that."""
    try:
        c = json.loads(raw)
    except (ValueError, RecursionError):
        return None
    ok = (
        isinstance(c, dict)
        and is_text(c.get("entry"))
        and isinstance(c.get("listing"), list)
        and all(isinstance(d, dict) and is_text(d.get("name"), d.get("kind")) for d in c["listing"])
        and isinstance(c.setdefault("sources", {}), dict)
        and all(
            isinstance(x, dict) and is_text(x.get("says")) and x.get("result") in sources.RESULTS
            for x in c["sources"].values()
        )
    )
    return c if ok else None


def attested(attestation):
    """What GitHub signed, or None if the signature isn't valid. Which signer counts is decided in Lean."""
    from sigstore.models import Bundle
    from sigstore.verify import policy

    try:
        b = Bundle.from_json(attestation)
        _, payload = verifier().verify_dsse(
            b, policy.OIDCIssuerV2("https://token.actions.githubusercontent.com")
        )
        said = {
            e.oid.dotted_string: e.value.value
            for e in b.signing_certificate.extensions
            if e.oid.dotted_string.startswith("1.3.6.1.4.1.57264.1.")
        }

        def of(n):  # a short text in DER: its kind, its length, itself
            v = said[f"1.3.6.1.4.1.57264.1.{n}"]
            return v[2 + (v[1] & 127 if v[1] > 127 else 0) :].decode()

        (subject,) = json.loads(payload)["subject"]
        return {
            "check": f"{of(9).split('@')[0]}@{of(10)}",
            "computer": of(11),
            "digest": subject["digest"].get("sha256", ""),
            "repository": of(15),
            "time": b.signing_certificate.not_valid_before_utc.strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            ),  # it is made when it is used, and counts for ten minutes
            "at": of(12).removeprefix(HUB),
            "commit": of(13),
            "owner": of(16).removeprefix(HUB),
        }
    except Exception:
        return None  # whatever is wrong with it, it is no signature


@functools.lru_cache(maxsize=None)
def verifier():
    import logging

    from sigstore.verify import Verifier

    logging.getLogger("sigstore").setLevel(
        logging.ERROR
    )  # it warns that it stays offline, which is what is asked of it
    return Verifier.production(
        offline=True
    )  # the keys come with the package, so nobody is asked and nobody is told


# ---------------------------------------------------------------- what this project uses


def notes(p):
    """used/packages.json: whose work the person allowed, and what was last heard of each file."""
    try:
        n = json.loads((p.root / "used" / "packages.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        n = {}
    except ValueError:
        raise Problem(
            "used/packages.json can't be read. Take it back from Git, or use the projects again"
        )
    return {"people": n.get("people", {}), "news": n.get("news", {})}


def known(people):
    """The lists of keys known for each tag: more than one, if somebody's keys part."""
    return [
        [t, [{"bySpare": False, **k} for k in l]]
        for t, x in people.items()
        if "keys" in x
        for l in (x["keys"], *x.get("other_keys", []))
    ]


def met(person, chain):
    """Keep the keys that a file names for somebody known. If they part from those kept so far, both lists stay, since which one counts needs both."""
    first, *more = keys.together([l for _, l in known({"": person})], keys.told(chain))
    person["keys"] = first
    if more:
        person["other_keys"] = more
    else:
        person.pop("other_keys", None)


def policy(p, blocked, more=()):
    people = notes(p)["people"]
    return {
        "checks": chosen()[0],
        "blocked": blocked,
        "keys": known(people),
        "allowed": [*people, *more],
    }


@functools.lru_cache(maxsize=None)
def opened(data):
    return Package(data)


def used(p):
    """The published files this project uses, by key, each checked again: its signature, and that the Lean files made from it are untouched."""
    out, there = {}, sorted((p.root / "used").glob("*.zip"))
    lean = {f.stem for f in (p.root / "Used").rglob("*.lean")}
    if extra := sorted(lean - {f.stem for f in there} - {"Kept"}):
        raise Problem(
            f"Used/{extra[0]}.lean was not written by `organum use`. Files there are only for other people's work: move yours elsewhere"
        )
    if not there:
        return out
    for f in there:
        k = opened(f.read_bytes())
        if k.key != f.stem:
            raise Problem(f"used/{f.name} holds {k.key}. Take it out")
        out[k.key], k.inside = k, out
    if no := next(filter(None, (lacks(k, out) for k in out.values())), None):
        raise Problem(f"{no}. Use it again: organum use OWNER/PROJECT")
    for k, (_, no) in zip(
        out.values(),
        shared(policy=policy(p, []), offers=[k.offer() for k in out.values()])["unused"],
    ):  # the blocklist was read when it came in
        if no:
            raise Problem(f"used/{k.key}.zip can't be used: {no}")
        for f, text in files(k).items():
            if not (p.root / f).is_file() or (p.root / f).read_text(encoding="utf-8") != text:
                raise Problem(
                    f"{f} is not what {k.key} says. Write it again: organum use {k.facts['at']}"
                )
    return out


def files(k):
    """The files that make a package part of a project."""
    needs = "".join(f"import {m}\n" for m in (k.mathlib() or {"modules": []})["modules"]) + "".join(
        f"import Used.{n}\n" for n in sorted(k.bundle["used"])
    )
    return {
        "Used/Kept.lean": (HERE / "Kept.lean").read_text(encoding="utf-8"),
        f"used/{k.key}.data": k.bundle["data"],
        f"Used/{k.key}.lean": f"import Organum.Core\nimport Used.Kept\n{needs}\n/-! {k.project}, published in {k.facts['at'] if k.facts else 'a repository'}. Written by `organum use`; don't edit it.\nThe data: {digest(k.bundle['data'].encode())} -/\n\n"
        f'keep_declarations Organum.{k.key} from "used/{k.key}.data"\n\nnamespace Organum.{k.key}      -- so that `open {k.key}` works\nend Organum.{k.key}\n',
    }


def install(root, packages):
    for k in packages:
        for f, text in files(k).items():
            write(root / f, text)
    lake = root / "lakefile.toml"
    if not lake.is_file():
        raise Problem(
            "this project has no lakefile.toml, so the tool can't add what others published. Projects of `organum new` have one"
        )
    text = lake.read_text(encoding="utf-8")
    if not re.search(r'(?m)^name\s*=\s*"Used"', text):
        text = re.sub(
            r'(?m)^(defaultTargets\s*=\s*\[(?!\s*"Used"\]).*?)\]', r'\1, "Used"]', text
        )  # so that it is built with the project
        write(
            lake,
            text.rstrip()
            + '\n\n[[lean_lib]]      # what other people published, see `organum use`\nname = "Used"\nglobs = ["Used.+"]\n',
        )


def asked(p):
    """The challenges in what this project uses, each as its author certified it. They can't have changed since: the file is signed."""
    return {
        n: {
            "says": one_line(k.bundle["words"].get(n, "")),
            "certified": f"{k.certified(n)}, in {k.project} by {k.by()}",
            "by": k.called(),
            "doubt": bool(c["ai"] or (c.get("entered") or {}).get("ai")),
            "fingerprint": c["fingerprint"],
            "all": k.certifications(n),
            "wrote": f"{k.called(80)} ({k.tag})"
            + (f", written with {', '.join(k.wrote(n))}" if k.wrote(n) else ""),
            "module": f"Used.{k.key}",
            "beside": [d["name"] for d in k.listing],
        }
        for k in used(p).values()
        for n, c in k.bundle["challenges"].items()
    }


def standing(p, records):
    """Of these records, those of other people that no longer stand, each with why, and those whose source is gone, each with where it was."""
    here, news = used(p), notes(p)["news"]
    theirs = [
        r
        for r in records
        if (m := re.match(r"Organum\.([A-Z]\w*_[0-9a-f]{32})\.", r)) and m[1] in here
    ]
    if not theirs:
        return {}, {}
    items, why, at, lists = [], {}, {}, {}
    for t, l in known(notes(p)["people"]):
        lists.setdefault(t, []).append(l)
    unsure = [k for k in here.values() if len(lists.get(k.tag, ())) > 1]
    lost = {
        k.key
        for k, ok in zip(
            unsure, keys.counting([(lists[k.tag], k.keys, k.facts["time"]) for k in unsure])
        )
        if not ok
    }
    from .challenges import objected  # which is above this file

    signed_ = {
        (s["tag"], f): s["why"] or "it is not known why"
        for s in objected(p)
        if s["says"] == "wrong"
        for f in s["about"]
    }
    for key, k in here.items():
        n = news.get(key, {})
        for d in k.listing:
            if d["kind"] != "record":
                continue
            wrong = {**k.why_wrong(), **n.get("wrong", {})}.get(d["name"]) or signed_.get(
                (k.tag, k.bundle["records"].get(d["name"], {}).get("fingerprint"))
            )
            if key in lost:
                wrong = "-"
            why[d["name"]] = (
                "two new keys of its maker follow the same one, and this is signed with one that doesn't count"
                if key in lost
                else "Organum blocks where it was published"
                if n.get("blocked")
                else f"its author said it is wrong: {one_line(wrong)}"
                if wrong
                else "it isn't there"
            )
            at[d["name"]] = k.facts["at"]
            items.append(
                {
                    "name": d["name"],
                    "owner": k.tag,
                    "on": [],
                    "wrong": wrong,
                    "withdrawn": False,
                    "blocked": bool(n.get("blocked")),
                    "gone": bool(n.get("gone")),
                }
            )
    said = shared(library={"items": items, "notices": [], "admins": []}, rests=theirs)
    return {r: why.get(r, "it isn't there") for r in said["fallen"]}, {
        r: at[r] for r in said["gone"] if r not in said["fallen"]
    }


def heed(p):
    """Read the blocklist again for what is in use already, since a block must reach the copies people have. Says so if it can't be read."""
    here = used(p)
    if not here:
        return []
    listed, n = blocklist(), notes(p)
    if listed is None:
        return [
            "! The blocklist can't be read now, so work that was blocked lately may still count here. Check again when you're online"
        ]
    for key, k in here.items():
        news = n["news"].setdefault(key, {})
        news.pop("blocked", None)
        if k.facts["repository"] in listed:
            news["blocked"] = True
    keep(p, n)
    return []


def keep(p, n):
    f, text = p.root / "used" / "packages.json", json.dumps(n, indent=1, ensure_ascii=False) + "\n"
    if not f.is_file() or f.read_text(encoding="utf-8") != text:
        write(f, text)


# ---------------------------------------------------------------- making a file to publish, on the author's computer, and checking it, on GitHub


def names(p):
    """The names of a project's declarations as others see them."""
    return lambda n: re.sub(
        rf"^Organum\.{re.escape(p.name)}(?=\.|$)", f"Organum.{p.name}_{p.submitter}", n
    )


def renamed(data, project, tag):
    """The same declarations, with Organum.Ponds as Organum.Ponds_TAG, so that two projects of one name can be used together."""
    texts, out = {}, []
    for line in data.splitlines():
        if line.startswith('{"in":') or '"str":{' in line:
            d = json.loads(line)
            if "in" in d and "str" in d:
                texts[d["in"]] = d["str"]["str"]
                if d["str"]["str"] == project and texts.get(d["str"]["pre"]) == "Organum":
                    d["str"]["str"] = f"{project}_{tag}"
                    line = json.dumps(d, ensure_ascii=False, separators=(",", ":"))
        out.append(line)
    return "\n".join(out) + "\n"


def publication(p):
    try:
        return json.loads((p.root / "publication.json").read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        raise Problem(
            "there is no publication.json, where the author says what they publish and under which licence. `organum publish` writes it"
        )


def make(p):
    """The project as a bundle. Its last check must have passed on these very files."""
    from . import challenges as chal

    try:
        last = json.loads(p.last_check.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        raise Problem("run `organum check` first")
    if not last["passed"] or last["files"] != files_hash(p):
        raise Problem("the project didn't pass a check as it is now. Run `organum check`")
    if (p.root / "lean-toolchain").read_text(encoding="utf-8").strip() != toolchain():
        raise Problem(
            f"this version of Organum publishes only projects on {toolchain()}. Put that in lean-toolchain"
        )
    k = keys.own(p.submitter)
    if not k:
        raise Problem(NO_KEY.format(p.submitter))
    data, to, retracted, of = (
        renamed(prints.exported(p), p.name, p.submitter),
        names(p),
        rec.notes(p, "retractions"),
        base.imports(f.read_text(encoding="utf-8") for f in p.modules().values()),
    )
    if of and not p.mathlib:
        raise Problem("the project imports Mathlib. Say so with `mathlib = true` in organum.toml")
    own = [r for r in last["records"] if r["name"].startswith(f"Organum.{p.name}.")]
    words = {to(d["name"]): d["doc"] for d in [*last["claims"], *own, *last["words"]]}
    on = used(p)
    b = {"used": {n: u.digest for n, u in on.items()}, "data": data}
    said, runs = (
        prints.package(b, on.values(), f"{p.name}_{p.submitter}"),
        {f"Organum.{p.name}.{r['name']}": rec.run_details(r) for r in p.records if r.get("run")},
    )
    made = {f"Organum.{p.name}.{r['name']}": m for r in p.records if (m := sources.told(p, r))}
    files = {
        f"Organum.{p.name}.{r['name']}": {"fingerprint": rec.original_hash(p, r), "kept": True}
        for r in p.records
        if r.get("originals") or r.get("fetched_from")
    }  # the tool keeps every original in the project's folder
    keep_ = (
        "who",
        "by",
        "ai",
        "when",
        "entered",
        "fingerprint",
        "checker",
        "limits",
        "explained",
        "wrong",
        "signed",
    )

    def certified(cs):
        first, *more = [{x: c[x] for x in keep_ if x in c} for c, _ in cs]
        return {
            **first,
            **(
                {"also": more}
                if (more := [c for c in more if c["fingerprint"] == first["fingerprint"]])
                else {}
            ),
        }

    return {
        "standard": STANDARD,
        "project": p.name,
        "maker": {"tag": p.submitter, "called": p.who, "keys": k["keys"]},
        "checker": {"name": "Lean", "version": toolchain()},
        "declared": publication(p)["declared"],
        **({"mathlib": {"rev": base.REV, "modules": of}} if of else {}),
        "words": words,
        "records": {
            to(r["name"]): {
                "fingerprint": said.record(to(r["name"]), r["doc"]),
                **({"run": runs[r["name"]]} if r["name"] in runs else {}),
                **({"original": files[r["name"]]} if r["name"] in files else {}),
                **({"made": made[r["name"]]} if r["name"] in made else {}),
            }
            for r in own
        },
        "challenges": {to(n): certified(cs) for n, cs in chal.certifications(p).items()},
        "written": {to(n): ais for n, ais in last["written"].items()},
        "wrong": {
            to(r["name"]): {
                "record": to(r["name"]),
                "reason": w["reason"],
                "who": w.get("who") or "unknown",
                "called": w["by"],
                "day": w["when"][:10],
                "replacement": to(f"Organum.{p.name}.{w['replacement']}")
                if w.get("replacement")
                else None,
            }
            for r in own
            if (w := retracted.get(r["id"]))
        },
        "connectors": [],
        **b,
    }


def said_here(p, b, key):
    """What the author says about their own records, signed: which they compared with a source, and which they are the source of."""
    last, notes_, to = (
        json.loads(p.last_check.read_text(encoding="utf-8")),
        rec.notes(p, "compared"),
        names(p),
    )
    said = [
        (b["records"][to(r["name"])]["fingerprint"], n)
        for r in last["records"]
        if (n := notes_.get(r["id"]))
        and not n["ai"]
        and n.get("who") == p.submitter
        and to(r["name"]) in b["records"]
    ]
    return [
        sig.sign(
            key, p.who, [f], "source" if n.get("as_source") else "compared", n["source"], n["rows"]
        )
        for f, n in said
    ]


NO_KEY = (
    "this computer has no key for {0}, the `submitter` in organum.toml, so it can't sign what you publish. `organum show me` says your tag. If this project is yours, "
    "put that tag there and run `organum record`, then `organum check`. If the key is on another computer: organum set key FILE"
)


def pack(b, private, on=(), signed=()):
    """The signed file, as its author's computer makes it, with the files it is built on and the signatures on its entries. The maker's own
    names each entry by its fingerprint, so that one entry can travel without the others."""
    raw, about = (
        json.dumps(b, ensure_ascii=False).encode(),
        {x["fingerprint"] for k in ("records", "challenges") for x in b[k].values()},
    )
    mine = (
        [sig.sign({**b["maker"], "private": private}, b["maker"]["called"], about, "made")]
        if about
        else []
    )
    return zipped(
        {
            "entry.json": raw,
            "entry.sig": keys.sign(private, raw, keys.ENTRY).encode(),
            "signatures.json": json.dumps([*mine, *signed], ensure_ascii=False).encode(),
            **together(on),
        }
    )


def zipped(parts):
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
        for n, data in parts.items():
            z.writestr(n, data)
    return out.getvalue()


def inspect(data, blocked, checks=(), get=None):
    """What is in a signed file: its `check.json`, once everything in it was read again without running anything of its author's. Raises why
    it may not be published."""
    signed_ = Package(data)
    b, errors, listing, certificates, found = (
        signed_.bundle,
        [signed_.unsigned] if signed_.unsigned else [],
        [],
        [],
        {},
    )
    key, inside = signed_.key, signed_.inside
    if no := signed_.incomplete():
        errors.append(no)
    if b["checker"]["version"] != toolchain():
        errors.append(f"it was made with {one_line(b['checker']['version'])}, not {toolchain()}")
    if inside:
        rule = {"checks": [*CHECKS, *checks], "blocked": blocked, "keys": [], "allowed": []}
        errors += [
            f"{k.key}, which it uses: {no}"
            for k, (no, _) in zip(
                inside.values(),
                shared(policy=rule, offers=[k.offer() for k in inside.values()])["unused"],
            )
            if no
        ]
    if not errors:
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
            d = Path(d).resolve()
            write(d / "lean-toolchain", toolchain() + "\n")
            write(
                d / "lakefile.toml",
                f'name = "inspected"\ndefaultTargets = ["Used"]\n\n[[require]]\nname = "organum"\npath = {json.dumps(organum().as_posix())}\n',
            )
            this = Package.__new__(Package)
            this.bundle, this.key, this.project, this.facts = (
                b,
                key,
                b["project"],
                None,
            )  # not through a signature, since none is there yet
            install(d, [*inside.values(), this])
            if any(k.mathlib() for k in [*inside.values(), this]):
                base.ready(d)
            try:
                build(d)
            except Problem as e:
                errors.append("Lean does not accept it: " + str(e)[-600:])
            else:
                write(
                    d / "names",
                    "\n".join(n for k in [this, *inside.values()] for n in k.bundle["words"])
                    + "\n",
                )
                out = run(
                    ["lake", "env", "lean", "--run", str(script("Listed")), f"Used.{key}", "names"],
                    d,
                )
                if out.returncode:
                    raise Problem("could not read it:\n" + (out.stderr + out.stdout)[-800:])
                *listing, last = [
                    json.loads(l) for l in out.stdout.splitlines() if l.startswith("{")
                ]
                certificates = last["certificates"]
                if not listing:
                    errors.append("there is nothing in it")
                try:
                    errors += untrue(b, inside.values(), key, listing) if listing else []
                except (LookupError, ValueError, TypeError, AttributeError, RecursionError):
                    errors.append("it speaks of something that isn't in it")
            if listing and not errors:
                found = sources.compare(b, made_again(d), get)
    no = shared(
        publication={
            "tag": signed_.tag,
            "errors": errors,
            "certificates": certificates,
            "intakes": [d["intake"] for d in listing if "intake" in d],
            "declared": b["declared"] or None,
        }
    )["unpublished"]
    if no:
        raise Problem(f"Organum doesn't publish it: {no}")
    return json.dumps(
        {"standard": STANDARD, "entry": signed_.digest, "listing": listing, "sources": found},
        ensure_ascii=False,
    ).encode()


def made_again(d):
    (d / "again").mkdir()
    return d / "again"


def untrue(b, on, key, listing):
    """What a file says about itself that isn't so: each fingerprint is made again, and each run and each mark is complete."""
    out, data, routes = (
        [],
        prints.package(b, on, key),
        {d["name"]: d["intake"]["route"] for d in listing if "intake" in d},
    )
    for n, c in b["challenges"].items():
        if any(
            data.challenge(n, b["words"].get(n, ""), x.get("limits")) != x["fingerprint"]
            for x in (c, *c.get("also", []))
        ):
            out.append(f"{one_line(n)} is not what was certified")
        if any(x.get("wrong") and x["wrong"]["who"] != x["who"] for x in (c, *c.get("also", []))):
            out.append(f"a mark on a certification of {one_line(n)} is not by whoever gave that")
    if set(routes) != set(b["records"]):
        out.append("its records and their fingerprints don't match")
    for n, r in b["records"].items():
        if n in routes and data.record(n, b["words"].get(n, "")) != r["fingerprint"]:
            out.append(f"the fingerprint of {one_line(n)} is of something else")
        if r.get("run"):
            if no := shared(run={k: r["run"][k] for k in rec.RUN})["unrun"]:
                out.append(f"{one_line(n)}: {no}")
            elif routes.get(n) != rec.run_route(r["run"]):
                out.append(f"{one_line(n)} says another run than its details")
        elif routes.get(n, "").startswith("run:"):
            out.append(f"{one_line(n)} came from a run, and its details are missing")
    for n, w in b["wrong"].items():
        if no := shared(
            mark={k: w.get(k) for k in ("record", "reason", "who", "day", "replacement")}
        )["unmarked"]:
            out.append(f"the mark on {one_line(n)}: {no}")
        elif (
            w["record"] != n
            or n not in b["records"]
            or w["replacement"]
            and w["replacement"] not in b["records"]
        ):
            out.append(f"the mark on {one_line(n)} speaks of a record that isn't here")
        elif not shared(
            marks=[
                {
                    "owner": b["maker"]["tag"],
                    "retraction": {
                        k: w.get(k) for k in ("record", "reason", "who", "day", "replacement")
                    },
                }
            ]
        )["wrong"]:
            out.append(f"the mark on {one_line(n)} is not by whoever entered it")
    return out


def main(args):
    """For the workflow on GitHub: `python -m organum.share inspect ZIP FOLDER COMMIT`. It leaves entry.json, entry.sig and check.json in the folder."""
    from .project import find_lean

    find_lean()
    if args[0] == "inspect":
        data = Path(args[1]).read_bytes()
        raw, k = (
            inspect(data, blocklist(), [f"{WORKFLOW}@{args[3]}"] if args[3:] else ()),
            Package(data),
        )  # the commit of the workflow that runs this
        for n, part in (
            ("entry.json", k.raw),
            ("entry.sig", k.signature.encode()),
            ("check.json", raw),
            ("signatures.json", json.dumps([x for _, x in k.signed], ensure_ascii=False).encode()),
            *together(k.inside.values()).items(),
        ):
            (Path(args[2]) / n).parent.mkdir(parents=True, exist_ok=True)
            (Path(args[2]) / n).write_bytes(part)
        print(digest(raw))


# ---------------------------------------------------------------- what the person does

ASKED = [
    (
        "mayShare",
        "May you share everything in it, so nobody else's work or data without their permission",
    ),
    ("noIndividuals", "Is it free of records about individual people, also without their names"),
    (
        "noClosedTopics",
        "Does it stay out of the closed topics: weapons, and biology or chemistry that could do serious harm",
    ),
]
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
    if (
        out.returncode
        or not m
        or run(["git", "rev-parse", "HEAD"], p.root).returncode
        or Path(git(p, "rev-parse", "--show-toplevel")).resolve() != p.root
    ):
        raise Problem(
            "this project is not on GitHub yet. In VS Code: open its folder, then Source Control > Publish Branch > public repository. Then run this again.\n"
            "In a terminal: make an empty public repository at https://github.com/new, then\n"
            '  git init -b main; git add -A; git commit -m "Start"\n  git remote add origin https://github.com/YOU/NAME; git push -u origin main'
        )
    return m[1]


def git(p, *a):
    out = run(["git", *a], p.root)
    if out.returncode:
        raise Problem(f"`git {a[0]}` failed: {(out.stderr or out.stdout).strip()[-400:]}")
    return out.stdout.rstrip()


def publish(p, ask, yes):
    """Ask what the author must say, then send this version to their own repository, where Organum's check runs. `ask` puts a question,
    `yes` one that is answered with yes."""
    if not KEY.fullmatch(f"{p.name}_{p.submitter}"):
        raise Problem("organum.toml: `submitter` must be your tag. `organum show me` shows it")
    if not (key := keys.own(p.submitter)):
        raise Problem(NO_KEY.format(p.submitter))
    at, signed = repository(p), sig.kept(p)
    written = {"publication.json", ".github/workflows/publish.yml", MADE}
    status = [l[3:].strip('"') for l in git(p, "status", "--porcelain", "-uall").splitlines()]
    if left := [f for f in status if f not in written]:
        raise Problem(
            f"commit your work first, so that people can find what you publish: {', '.join(left[:8])}"
            + (f" and {len(left) - 8} more" if len(left) > 8 else "")
        )
    before = (
        publication(p)
        if (p.root / "publication.json").is_file()
        else {"version": 0, "declared": {}}
    )
    version = max([before["version"], *(versions(at) or [])]) + 1
    known = json.loads(p.last_check.read_text(encoding="utf-8")) if p.last_check.is_file() else None
    if not known or not known["passed"] or known["files"] != files_hash(p):
        raise Problem("the project didn't pass a check as it is now. Run `organum check`")
    print(
        f"This publishes {p.name}, version {version}, as {p.who}, tag {p.submitter}, from {HUB}{at}:\n  {len(known['claims'])} claims, {len(known['records'])} records, {len(known['challenges'])} challenges\n"
        "* Everybody can read, copy and use it. You can publish corrections, or delete it, but copies that others made stay.\n"
        "* GitHub signs that it passed Organum's check. That signature stays in a public log for good: it holds the repository's name, your account and a\n"
        "  fingerprint, not your data, and it stays when you delete everything else.\n"
        '* You answer for what you publish. What Organum refuses is in the guide, under "Publish".\n'
    )
    licence = ask(
        "The licence others may use it under", before["declared"].get("licence") or "CC-BY-4.0"
    )
    said = {"licence": licence, **{k: yes(q) for k, q in ASKED}}
    from . import trust  # which uses this file

    known = before["declared"].get("ais") or list(
        dict.fromkeys(
            [
                *(a for m in p.modules() for a in trust.helped(p, m)),
                *(a for ais in known.get("written", {}).values() for a in ais),
                *(r["read_by"] for r in p.records if r.get("read_by")),
            ]
        )
    )
    helped = ask(
        "Did an AI help to make it? Its name, or no. Both are fine, and readers will see it",
        ", ".join(known) or None,
    )
    if not helped:
        raise Problem("nothing was published: name the AI that helped, or say no")
    said["ais"] = (
        []
        if helped.lower() in ("no", "none")
        else [x.strip() for x in helped.split(",") if x.strip()]
    )
    no = shared(
        publication={
            "tag": p.submitter,
            "errors": [],
            "certificates": [],
            "intakes": [],
            "declared": said,
        }
    )["unpublished"]
    if no:
        raise Problem(f"nothing was published: {no}")
    if not yes(f"Publish it now in {at}"):
        raise Problem("nothing was published")
    write(
        p.root / "publication.json",
        json.dumps(
            {"version": version, "declared": said, "by": p.submitter}, indent=1, ensure_ascii=False
        )
        + "\n",
    )
    write(p.root / ".github" / "workflows" / "publish.yml", CALLER)
    (p.root / MADE).parent.mkdir(exist_ok=True)
    (p.root / MADE).write_bytes(
        pack(b := make(p), key["private"], used(p).values(), [*said_here(p, b, key), *signed])
    )
    git(p, "add", *sorted(written))
    git(p, "commit", "-qm", f"Publish version {version}", "--", *sorted(written))
    git(p, "tag", f"{TAG}{version}")
    git(p, "push", "origin", "HEAD", f"{TAG}{version}")
    print(
        f"✓ version {version} is signed with your key and sent. The check takes a few minutes: {HUB}{at}/actions\n"
        f"  To be found by others, give the repository the label `organum`, once: {HUB}{at} > the wheel beside About > Topics.\n"
        f"  Once the check is green, anybody can use it: organum use {at}"
    )


def described(k, words=(), answers=None):
    """What a package holds, for a person to read. The words are its author's. `answers`, if known, are the projects that answer each challenge."""
    b, out = k.bundle, []
    routes = {
        d["name"]: d["intake"].get("route", "")
        for u in [k, *k.uses()]
        for d in u.listing
        if isinstance(d.get("intake"), dict)
    }
    ran = (
        {n for n, x in zip(routes, shared(routes=list(routes.values()))["ran"]) if x}
        if routes
        else set()
    )
    asks = {n for u in [k, *k.uses()] for n in u.bundle["challenges"]}
    for d in k.listing:
        kind = "challenge" if d["name"] in b["challenges"] else d["kind"]
        text = [
            f"  {kind} {d['name'].removeprefix(f'Organum.{k.key}.')}: {one_line(b['words'].get(d['name'], ''))}"
        ]
        if d["kind"] != "record" and (ais := k.wrote(d["name"])):
            text.append(f"      written with {', '.join(ais)}")
        if kind == "claim":
            text.append(
                f"      {one_line(d.get('says', '')).replace(f'Organum.{k.key}.', '').replace('Organum.', '')}"
            )
        if ran & {*d.get("records", [])} or d["name"] in ran:
            text.append(
                "      "
                + ("it is what a program gave" if kind == "record" else "rests on a program's run")
                + ", and Lean didn't check what the program did"
            )
        if d.get("states") in asks:
            text.append(
                f"      answers {d['states'].removeprefix(f'Organum.{k.key}.').removeprefix('Organum.')}"
            )
        if kind == "challenge":
            text.append(f"      {k.certified(d['name'])}")
            if x := b["challenges"][d["name"]].get("explained"):
                text.append(
                    f"      before that, {one_line(x['by'], 80)} put its Lean in plain words: {one_line(x['says'])}"
                )
            if answers is not None:
                text.append(
                    "      answered in " + ", ".join(sorted(answers[d["name"]]))
                    if answers.get(d["name"])
                    else "      open: no answer published yet"
                )
        if kind == "record" and (found := k.compared(d["name"])):
            text.append(f"      Organum's check: {found}")
        text += [f"      {l}" for l in k.stated(d["name"])]
        if d["name"] in b["wrong"]:
            text.append(
                f"      ! its author says it is wrong: {one_line(b['wrong'][d['name']]['reason'])}"
            )
        if not words or any(w in " ".join([k.project, *text]).lower() for w in words):
            out.append((("challenge", "claim", "record", "word").index(kind), text))
    return [l for _, t in sorted(out, key=lambda x: x[0]) for l in t]


def use(p, at, yes):
    """Take the newest version of somebody's project in, after the person agreed to use work of its maker."""
    m = re.fullmatch(rf"(?:{re.escape(HUB)})?([\w.-]+/[\w.-]+?)(?:\.git)?/?", at)
    if not m:
        raise Problem(
            "say whose project: organum use OWNER/PROJECT, as in its address on GitHub. `organum find` lists some"
        )
    k = newest(m[1])
    if not k:
        raise Problem(f"{m[1]} has not published anything that passed Organum's check")
    if no := k.incomplete():
        raise Problem(f"{m[1]} can't be used: {no}")
    came = {k.key: k, **k.inside}
    lean = (
        (p.root / "lean-toolchain").read_text(encoding="utf-8").strip()
        if (p.root / "lean-toolchain").is_file()
        else toolchain()
    )
    if k.bundle["checker"]["version"] != lean:
        raise Problem(
            f"{m[1]} was published with {one_line(k.bundle['checker']['version'])}, and this project is on {lean}. Both must be on the same version of Lean: ask its author to publish it again, or change this project"
        )
    if not p.mathlib and (on := [u.project for u in came.values() if u.mathlib()]):
        raise Problem(
            f"{', '.join(on)} builds on Mathlib, which this project doesn't have. To add it, put `mathlib = true` near the top of organum.toml, and run `organum check` once. It takes 8 GB of disk"
        )
    mine = used(p)
    for key, u in mine.items():  # what stays must still find the versions it was made with
        if key not in came:
            for v in u.uses():
                if v.key in came and came[v.key].digest != v.digest:
                    raise Problem(
                        f"{u.project}, which you use, needs another version of {v.key}. Update {u.project} first: organum use {u.facts['at']}"
                    )
    offers, blocked = [u.offer() for u in came.values()], blocklist()
    doubts = shared(policy=policy(p, blocked), offers=offers)["unused"]
    before, parted = notes(p), notes(p)
    for u in came.values():
        if not u.unsigned and u.facts and (x := parted["people"].get(u.tag)):
            met(x, u.keys)
    if parted != before:
        keep(
            p, parted
        )  # also if it is refused below: if somebody's keys part, that is known from now on
    for u, (doubt, _) in zip(came.values(), doubts):
        if doubt:
            raise Problem(f"{u.project} by {u.by()} can't be used: {doubt}")
    new = [u for u, (_, no) in zip(came.values(), doubts) if no]
    n = notes(p)
    for u in {u.tag: u for u in new}.values():
        print(
            f"{u.project}, published in {HUB}{u.facts['at']} by {u.by()}{u.helped()}\n"
            + "\n".join(described(u)[:40])
            + "\n"
            + (
                f"\n! {u.tag} is your own tag, and it is signed with your key.\n"
                if u.tag == p.submitter
                else ""
            )
            + "\nOrganum's check passed on it: Lean accepts every proof. That doesn't show that its records are true."
        )
        if not yes(f"Use work of {u.called()}, tag {u.tag}, in this project"):
            raise Problem("nothing was taken in")
        n["people"][u.tag] = {
            **n["people"].get(u.tag, {}),
            "called": u.called(80),
            "github": u.facts["owner"],
        }
        n["people"][u.tag].setdefault("keys", keys.told(u.keys))
    for u in came.values():
        met(
            n["people"][u.tag], u.keys
        )  # a key that took over since is the one that counts from now on
    install(p.root, came.values())
    for u in came.values():
        (p.root / "used" / f"{u.key}.zip").write_bytes(u.alone())
        n["news"].pop(u.key, None)
    keep(p, n)
    build_used(p, came)
    print(
        f"✓ {k.project} is in this project, as it was at {k.facts['commit'][:10]}. Use it with `import Used.{k.key}`:\n"
        + "\n".join(described(k)[:40])
        + f"\n  Their names start with `Organum.{k.key}.`. Commit the folders used and Used with your work"
    )


def build_used(p, keys):
    if p.mathlib:
        base.ready(p.root)
    out = run(["lake", "build", *(f"Used.{k}" for k in keys)], p.root)
    if out.returncode:
        raise Problem(
            "Lean does not accept what was taken in:\n" + (out.stdout + out.stderr).strip()[-600:]
        )


def look(p):
    """Ask where each work in use was published whether it is still there, what its author says is wrong now, and whether there is a newer version.
    Gives {key: the newest version, or None}, for those that could be asked, and what to tell about the others."""
    here = used(p)
    if not here:
        return {}, []
    told, n, found = heed(p), notes(p), {}
    for key, k in here.items():
        at, news = k.facts["at"], {x: v for x, v in n["news"].get(key, {}).items() if x != "gone"}
        try:
            now = None if news.get("blocked") or versions(at) is None else newest(at)
        except Problem as e:
            told.append(
                f"! Couldn't look for corrections to {k.project} by {k.called(80)} now: {one_line(e)}. {last_look(p, key)}"
            )
            continue
        if not news.get("blocked") and not now:
            news["gone"] = True
        elif (
            now
            and now.key == key
            and now.facts
            and not shared(policy=policy(p, []), offers=[now.offer()])["unused"][0][0]
        ):
            news["wrong"] = {
                **news.get("wrong", {}),
                **now.why_wrong(),
            }  # a mark can't be taken back
        if (
            now
            and now.key == key
            and now.facts
            and not now.unsigned
            and key.rpartition("_")[2] in n["people"]
        ):
            met(n["people"][now.tag], now.keys)
            if n["people"][now.tag].get("other_keys"):
                told.append(
                    f"! The keys of {k.called(80)} ({now.tag}) part: two new ones follow the same key. Only one that the spare key announced counts, and otherwise neither. Ask them which one is theirs"
                )
        n["news"][key], found[key] = news, now
        if (
            now and now.key == key and now.digest == k.digest and len(now.signed) > len(k.signed)
        ):  # the same entries, and more people signed them
            if not shared(policy=policy(p, []), offers=[now.offer()])["unused"][0][0]:
                (p.root / "used" / f"{key}.zip").write_bytes(now.alone())
    keep(p, n)
    if found:
        write(
            p.root / ".organum" / "looked.json",
            json.dumps(
                {
                    **looks(p),
                    **dict.fromkeys(found, time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime())),
                },
                indent=1,
            )
            + "\n",
        )
    return found, told


def looks(p):
    """When this computer last looked for corrections to each work in use. It isn't kept with the project, since a copy elsewhere didn't look."""
    try:
        return json.loads((p.root / ".organum" / "looked.json").read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        return {}


def last_look(p, key):
    when = looks(p).get(key)
    return (
        f"Last looked on {when}"
        if when
        else "This computer never looked, so a correction may be missing here"
    )


def looked(p, records):
    """When somebody last looked for corrections to these records of other people, a line for each work they are from."""
    here = used(p)
    theirs = {m[1] for r in records if (m := re.match(r"Organum\.([A-Z]\w*_[0-9a-f]{32})\.", r))}
    small = lambda t: t[0].lower() + t[1:]
    return [
        f"corrections to {k.project} by {k.called(80)}: {small(last_look(p, key))}"
        for key, k in here.items()
        if key in theirs
    ]


def refresh(p):
    """The same for a person to read, about everything in use."""
    here = used(p)
    if not here:
        return ["This project uses nobody else's work. `organum find` shows what there is"]
    found, out = look(p)
    news = notes(p)["news"]
    for key, now in found.items():
        k, n = here[key], news[key]
        out.append(
            f"{k.project} by {k.by()}: "
            + (
                "! Organum blocks where it was published. What rests on its records no longer stands"
                if n.get("blocked")
                else f"its source is gone: {k.facts['at']} doesn't publish it any more. Your copy is signed, so it still counts"
                if n.get("gone")
                else f"a newer version is there: organum use {k.facts['at']}"
                if now.digest != k.digest
                else "up to date"
            )
        )
        out += [
            f"  ! {r.rsplit('.', 1)[-1]}: its author says it is wrong: {one_line(w)}"
            for r, w in n.get("wrong", {}).items()
        ]
    return out


def leave(p, key):
    """Take somebody's work out of the project again, by OWNER/PROJECT or by its name here. Returns the latter."""
    here = used(p)
    key = next((k.key for k in here.values() if k.facts["at"].lower() == key.lower()), key)
    if key not in here:
        raise Problem(
            f"this project doesn't use {key}. It uses: {', '.join(here) or 'nobody else'}"
        )
    if by := [k.key for k in here.values() if key in k.bundle["used"]]:
        raise Problem(f"{', '.join(by)} needs it")
    if at := [
        f.relative_to(p.root).as_posix()
        for f in p.modules().values()
        if re.search(rf"(?m)^import Used\.{key}\s*$", f.read_text(encoding="utf-8"))
    ]:
        raise Problem(f"{', '.join(at)} imports it. Take that out first")
    for f in (f"Used/{key}.lean", f"used/{key}.data", f"used/{key}.zip"):
        (p.root / f).unlink(missing_ok=True)
    return key


def opened_copy(at, mine, yes):
    """Somebody's project as it was when it passed the check, as a folder of one's own. Unlike `use`, this brings their files, which can run here."""
    m = re.fullmatch(rf"(?:{re.escape(HUB)})?([\w.-]+/[\w.-]+?)(?:\.git)?/?", at)
    if not m:
        raise Problem("say whose project: organum open OWNER/PROJECT, as in its address on GitHub")
    k = newest(m[1])
    if not k:
        raise Problem(f"{m[1]} has not published anything that passed Organum's check")
    if (blocked := blocklist()) is None:
        raise Problem("the blocklist could not be read, so nothing was opened. Try again later")
    if doubt := shared(
        policy={"checks": chosen()[0], "blocked": blocked, "keys": [], "allowed": []},
        offers=[k.offer()],
    )["unused"][0][0]:
        raise Problem(f"{m[1]} can't be opened: {doubt}")
    root = Path(k.project)
    if root.exists():
        raise Problem(f"{root} exists here already. Go to another folder, or move it away")
    if (k.facts["owner"] or "").lower() != OURS:
        print(
            f"{k.project}, published in {HUB}{k.facts['at']} by {k.by()}{k.helped()}\n\n! Organum's check passed on its proofs. It doesn't look at whether its files are safe to run, and `organum check` runs them on this computer.\n"
            f"  To build on its results without running anything of theirs, take it into a project of yours: organum use {k.facts['at']}"
        )
        if not yes(f"Open it, and trust {k.called()} with that"):
            raise Problem("nothing was opened")
    tag, called = mine()
    out = run(
        [
            "git",
            "-c",
            "core.autocrlf=false",
            "clone",
            "-q",
            "--no-checkout",
            "-o",
            "source",
            HUB + k.facts["at"],
            str(root),
        ],
        Path.cwd(),
        env={**os.environ, "GIT_TERMINAL_PROMPT": "0"},
    )
    if out.returncode:
        raise Problem("could not copy it: " + out.stderr.strip()[-300:])
    out = run(
        ["git", "-c", "core.autocrlf=false", "checkout", "-q", "-B", "main", k.facts["commit"]],
        root,
    )
    if out.returncode:
        raise Problem(
            f"could not copy the version that passed ({k.facts['commit'][:10]}): "
            + out.stderr.strip()[-300:]
        )
    toml = root / "organum.toml"
    if not toml.is_file():
        raise Problem(f"{m[1]} has no organum.toml at its top, so it can't be opened as a project")
    top, *parts = re.split(r"(?m)^(?=\[)", toml.read_text(encoding="utf-8"))
    top = (
        re.sub(r"(?m)^(submitter|called|opened)\s*=.*\n", "", top).rstrip()
        + f"\nopened = {json.dumps(k.tag)}\nsubmitter = {json.dumps(tag)}\ncalled = {json.dumps(called, ensure_ascii=False)}\n\n"
    )
    theirs = f"{json.dumps(k.tag)} = {json.dumps(k.called(80), ensure_ascii=False)}\n"
    parts = [
        x.replace("[[records]]", f'[[records]]\nsubmitter = "{k.tag}"', 1)
        if x.startswith("[[records]]") and not re.search(r"(?m)^submitter\s*=", x)
        else x.replace("[people]\n", "[people]\n" + theirs, 1)
        if x.startswith("[people]\n")
        else x
        for x in parts
    ]
    if not any(x.startswith("[people]\n") for x in parts):
        parts.append(
            ("" if not parts or parts[-1].endswith("\n\n") else "\n") + "[people]\n" + theirs
        )
    write(toml, top + "".join(parts))
    (root / MADE).unlink(missing_ok=True)
    (root / "publication.json").unlink(
        missing_ok=True
    )  # what its author declared, which is not yours to say
    return root


def find(words, allowed, person, no_ai=False, own=None):
    """Lines about what is published and matches. A person sees everything that passed; an AI only work of people the person allowed,
    since anybody can write anything in a description. With `no_ai`, work that its author made with an AI is left out. `own` is a tag whose work isn't shown."""
    names, total = search()
    blocked, out, hidden, left, passed = blocklist(), [], 0, 0, []
    if blocked is None:
        raise Problem("the blocklist could not be read, so nothing new is shown. Try again later")
    for at in names:
        try:
            k = newest(at)
        except Problem:
            k = None
        if (
            not k
            or shared(
                policy={
                    "checks": chosen()[0],
                    "blocked": blocked,
                    "keys": known(allowed),
                    "allowed": [],
                },
                offers=[k.offer()],
            )["unused"][0][0]
        ):
            continue
        passed.append(k)
    answers, users = {}, {}
    for k in passed:
        for d in k.listing:
            if d.get("states"):
                answers.setdefault(d["states"], set()).add(k.facts["at"])
        for u in k.bundle["used"]:
            users.setdefault(u, set()).add(k.facts["at"])
    for k in passed:
        if k.tag == own or not (lines := described(k, words, answers)):
            continue
        if not person and k.tag not in allowed:
            hidden += 1
            continue
        if no_ai and k.ais():
            left += 1
            continue
        out += [
            f"{k.project} by {k.by()}: organum use {k.facts['at']}",
            *([f"  made with an AI: {', '.join(k.ais())}"] if k.ais() else []),
            *([f"  used by {', '.join(sorted(users[k.key]))}"] if k.key in users else []),
            *lines[:12],
            *([f"  and {len(lines) - 12} lines more"] if len(lines) > 12 else []),
        ]
    if left:
        out.append(f"{left} more made with an AI, left out")
    if hidden:
        out.append(
            f"{hidden} more {'project matches' if hidden == 1 else 'projects match'}, by people whose work isn't used here yet. A person can see them in a terminal: organum find"
        )
    if total > len(names):
        out.append(f"These are from the {len(names)} projects that changed last, of {total}")
    return out or ["nothing published matches"]


# ---------------------------------------------------------------- the network


def fetch(url, most=LARGEST):
    """The bytes at an address."""
    try:
        with urllib.request.urlopen(
            urllib.request.Request(url, headers={"User-Agent": "organum"}), timeout=60
        ) as r:
            data = r.read(most + 1)
    except urllib.error.HTTPError as e:
        e.close()
        if e.code == 404:
            return None
        raise Problem(
            f"{urllib.parse.urlsplit(url).netloc} answered {e.code}"
            + (
                ". It allows only so many searches a minute: wait one, then try again"
                if e.code in (403, 429)
                else ""
            )
        )
    except OSError as e:
        raise Problem(
            f"could not reach {urllib.parse.urlsplit(url).netloc}: {getattr(e, 'reason', e)}"
        )
    if len(data) > most:
        raise Problem("the published file is too large")
    return data


def blocklist():
    """The numbers of the repositories Organum blocks, or None if that can't be known now."""
    try:
        text = fetch(chosen()[1], 2**20)
    except Problem:
        return None
    return (
        None
        if text is None
        else [w for l in text.decode().splitlines() if (w := l.split("#")[0].strip())]
    )


def versions(at):
    """The numbers of the versions a repository published or tried to, the newest first; None if there is no such repository."""
    out = run(
        ["git", "ls-remote", "--tags", HUB + at],
        HERE,
        env={**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "never"},
    )
    if out.returncode:
        if re.search(
            r"not found|could not read Username|Authentication failed|terminal prompts disabled",
            out.stderr,
        ):
            return None
        raise Problem("could not ask GitHub: " + out.stderr.strip()[-200:])
    return sorted(
        {int(n) for n in re.findall(rf"refs/tags/{TAG}([1-9]\d*)$", out.stdout, re.M)}, reverse=True
    )


def newest(at):
    """The newest version in a repository that passed the check, or None."""
    for n in (versions(at) or [])[:5]:  # one that didn't pass has no file
        if data := fetch(f"{HUB}{at}/releases/download/{TAG}{n}/organum.zip"):
            return Package(data)
    return None


def search(most=100):
    """The repositories that carry the label `organum`, last changed first, and how many there are."""
    found = json.loads(
        fetch(
            f"https://api.github.com/search/repositories?q=topic:organum+fork:true&sort=updated&per_page={most}"
        )
    )
    return [r["full_name"] for r in found["items"]], found["total_count"]


if __name__ == "__main__":
    import sys

    try:
        main(sys.argv[1:])
    except Problem as e:
        print(f"✗ {e}", file=sys.stderr)
        sys.exit(1)
