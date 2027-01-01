"""Who made something, shown with keys and without asking anybody. A maker has a private key, which stays on their computer, and signs
what they publish with it. Everybody can check that with the public key. The maker's tag is a fingerprint of their first public key, and
stays the same when they change keys.

Signatures are in SSH's own format (PROTOCOL.sshsig), so `ssh-keygen -Y verify` can check them too. What the keys mean, and which
one counts when, is decided in Lean (Organum/Standard.lean)."""

import base64
import datetime
import hashlib
import json
import os
import re
import struct
from pathlib import Path

from .project import Problem, write

TAG = re.compile(r"[0-9a-f]{32}")
ENTRY, CHANGE, STATEMENT = (
    "signed-entry",
    "key-change",
    "signed-statement",
)  # what a signature is for, so that one can't pass for the other. It names no product, since it can never change
TIME = re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", re.ASCII)
KIND = b"ssh-ed25519"
S = lambda b: struct.pack(">I", len(b)) + b  # a text as SSH writes it: its length, then itself


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def blob(public):
    """The bytes of a public key written as `ssh-ed25519 AAAA...`, in that one form only, so that a key has one tag."""
    try:
        kind, text = public.split(" ")
        b = base64.b64decode(text, validate=True)
        if (
            kind == KIND.decode()
            and len(b) == 51
            and b.startswith(S(KIND) + struct.pack(">I", 32))
            and base64.b64encode(b).decode() == text
        ):
            return b
    except (ValueError, AttributeError):
        pass
    raise Problem("this is not a public key of the kind that Organum uses, `ssh-ed25519 AAAA...`")


def fingerprint(text):
    return hashlib.sha256(text.encode()).hexdigest()


def tag(public):
    return hashlib.sha256(blob(public)).hexdigest()[:32]


def signed_text(data, purpose):
    return (
        b"SSHSIG" + S(purpose.encode()) + S(b"") + S(b"sha512") + S(hashlib.sha512(data).digest())
    )


def sign(private, data, purpose):
    """A signature on these bytes, as `ssh-keygen -Y sign` makes it."""
    from cryptography.hazmat.primitives.serialization import load_ssh_private_key

    k = load_ssh_private_key(private.encode(), None)
    b = (
        b"SSHSIG"
        + struct.pack(">I", 1)
        + S(blob(public_of(k)))
        + S(purpose.encode())
        + S(b"")
        + S(b"sha512")
        + S(S(KIND) + S(k.sign(signed_text(data, purpose))))
    )
    text = base64.b64encode(b).decode()
    return (
        "-----BEGIN SSH SIGNATURE-----\n"
        + "\n".join(text[i : i + 70] for i in range(0, len(text), 70))
        + "\n-----END SSH SIGNATURE-----\n"
    )


def verified(public, data, purpose, signature):
    """Whether this key signed these bytes for this purpose."""
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

    try:
        key = blob(public)
        m = re.fullmatch(
            r"-----BEGIN SSH SIGNATURE-----\r?\n([A-Za-z0-9+/=\r\n]+)-----END SSH SIGNATURE-----\s*",
            signature,
        )
        b = base64.b64decode("".join(m[1].split()), validate=True)
        start = (
            b"SSHSIG"
            + struct.pack(">I", 1)
            + S(key)
            + S(purpose.encode())
            + S(b"")
            + S(b"sha512")
            + struct.pack(">I", 83)
            + S(KIND)
            + struct.pack(">I", 64)
        )
        if not b.startswith(start) or len(b) != len(start) + 64:
            return False
        Ed25519PublicKey.from_public_bytes(key[-32:]).verify(b[-64:], signed_text(data, purpose))
        return True
    except (Problem, TypeError, ValueError, InvalidSignature):
        return False


def announced(chain):
    """What is signed when a key takes over: every key up to and with it, the first one first, without the last signature."""
    return json.dumps(
        [*chain[:-1], {k: v for k, v in chain[-1].items() if k != "signature"}],
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode()


def doubt(tag_, chain):
    """What is wrong with the keys that a file names for its maker, or None: the first gives the tag, and each other one was announced
    by the one before it or by that one's spare key."""
    if (
        not isinstance(chain, list)
        or not chain
        or not all(
            isinstance(k, dict)
            and all(isinstance(v, str) for v in k.values())
            and {"key", "spare", "since"} <= set(k)
            for k in chain
        )
    ):
        return "it doesn't name its maker's keys properly"
    try:
        for k in chain:
            blob(k["key"])
            if k["spare"]:
                blob(k["spare"])
    except Problem as e:
        return str(e)
    if tag(chain[0]["key"]) != tag_:
        return "its maker's tag is not the fingerprint of their first key"
    if not all(TIME.fullmatch(k["since"]) for k in chain):
        return "a key doesn't say since when it counts"
    for i in range(1, len(chain)):
        old, new = chain[i - 1], chain[i]
        if new["since"] < old["since"]:
            return "a key takes over before the one it follows"
        if not any(
            k and verified(k, announced(chain[: i + 1]), CHANGE, new.get("signature", ""))
            for k in (old["key"], old["spare"])
        ):
            return "a change of key is not signed by the key before it or by its spare key"
    return None


def told(chain):
    """The keys as Lean's rules read them, once `doubt` found nothing. `bySpare` says whether the spare key announced one, and not the key before it."""
    by_spare = lambda i: bool(
        i
        and chain[i - 1]["spare"]
        and not verified(
            chain[i - 1]["key"], announced(chain[: i + 1]), CHANGE, chain[i]["signature"]
        )
    )
    return [
        {**{k: x[k] for k in ("key", "spare", "since")}, "bySpare": by_spare(i)}
        for i, x in enumerate(chain)
    ]


def counting(items):
    """Which of these signatures count as their maker's, by Lean's rules: each is (the lists of keys known for the maker, the keys it names, when)."""
    from .platform import shared  # which is above this file

    return (
        shared(keys=[{"known": k, "offered": told(o), "time": t} for k, o, t in items])["counting"]
        if items
        else []
    )


def together(lists, new):
    """The lists of keys known for one maker, with a new one. A list that only goes further takes the place of its beginning, and one that parts from the others stays beside them."""
    begins = lambda a, b: a == b[: len(a)]
    return (
        [*lists]
        if any(begins(new, l) for l in lists)
        else [*(l for l in lists if not begins(l, new)), new]
    )


# ---------------------------------------------------------------- the person's own keys, on their computer


def public_of(k):
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    return k.public_key().public_bytes(Encoding.OpenSSH, PublicFormat.OpenSSH).decode()


def fresh():
    """A new key: (private, public)."""
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, NoEncryption, PrivateFormat

    k = Ed25519PrivateKey.generate()
    return k.private_bytes(Encoding.PEM, PrivateFormat.OpenSSH, NoEncryption()).decode(), public_of(
        k
    )


def folder():
    from .me import settings

    return settings().parent / "keys"


def path(tag_, spare=False):
    return folder() / f"{tag_}{'-spare' if spare else ''}.json"


def keep(tag_, chain, private, spare=False):
    """Write a key down where only this person can read it."""
    f = path(tag_, spare)
    folder().mkdir(parents=True, exist_ok=True)
    f.unlink(missing_ok=True)
    os.close(
        os.open(f, os.O_CREAT | os.O_WRONLY | os.O_EXCL, 0o600)
    )  # private before anything is in it
    write(
        f,
        json.dumps(
            {
                "note": "PRIVATE. Whoever has this file can sign as you. Never publish or send it.",
                "tag": tag_,
                "keys": chain,
                "private": private,
            },
            indent=1,
        )
        + "\n",
    )
    return f


def read(f):
    """One key file: {"tag", "keys", "private"}."""
    from cryptography.hazmat.primitives.serialization import load_ssh_private_key

    try:
        k = json.loads(Path(f).read_text(encoding="utf-8"))
        public = public_of(load_ssh_private_key(k["private"].encode(), None))
        if no := doubt(k["tag"], k["keys"]):
            raise Problem(f"{f}: {no}")
        return {**{x: k[x] for x in ("tag", "keys", "private")}, "public": public}
    except FileNotFoundError:
        raise Problem(f"no file {f}")
    except (ValueError, KeyError, TypeError, AttributeError):
        raise Problem(f"{f} is not a key file of the tool")


def start():
    """A first key and its spare. Returns the tag."""
    (private, public), (spare_private, spare) = fresh(), fresh()
    t, chain = tag(public), [{"key": public, "spare": spare, "since": now()}]
    keep(t, chain, private)
    keep(t, chain, spare_private, spare=True)
    return t


def own(tag_):
    """The key this computer signs with for this tag, or None."""
    if not TAG.fullmatch(tag_) or not path(tag_).is_file():
        return None
    k = read(path(tag_))
    if k["public"] != k["keys"][-1]["key"]:
        raise Problem(f"{path(tag_)} doesn't hold the key that counts now for {tag_}")
    return k


def change(f, since=None):
    """A new key and a new spare, announced by the key in this file: the one that counts now, or its spare. The tag stays."""
    old = read(f)
    here = own(old["tag"])
    chain = max(
        [old["keys"], *([here["keys"]] if here else [])], key=len
    )  # a spare put away earlier may not know the newest keys
    if old["public"] not in (chain[-1]["key"], chain[-1]["spare"]):
        raise Problem("this is neither the key that counts now nor its spare key")
    if since and not TIME.fullmatch(since):
        raise Problem("say since when the old key no longer counts as a day, such as 2026-12-25")
    (private, public), (spare_private, spare) = fresh(), fresh()
    new = {"key": public, "spare": spare, "since": since or now()}
    chain = [*chain, {**new, "signature": sign(old["private"], announced([*chain, new]), CHANGE)}]
    if no := doubt(old["tag"], chain):
        raise Problem(no)
    keep(old["tag"], chain, private)
    keep(old["tag"], chain, spare_private, spare=True)
    return old["tag"]
