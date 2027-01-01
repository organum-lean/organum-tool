"""Programs that an AI wrote, run where only the files they name exist, without internet, and files fetched for them.

  organum-mcp --closed FOLDER shut PROGRAM INPUT ...    runs it so and prints what it gives. Of a crash it says the line and the kind of error, never more

It needs Linux, or Ubuntu in Windows, and bubblewrap."""

import builtins
import concurrent.futures as cf
import csv
import hashlib
import io
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

HOW = "programs of your own need a sealed-off space, which this computer doesn't offer. The person can install it in a terminal: sudo apt install bubblewrap. It works on Linux, and in Ubuntu on Windows"
sha = lambda b: hashlib.sha256(b).hexdigest()
OUT, MEMORY = 64_000_000, 8 << 30  # what it may print, and the memory it may take


def space(work):
    """What to put before a command so that it sees Python, the folder `work`, and nothing else."""
    if not (sys.platform == "linux" and shutil.which("bwrap")):
        return None
    base = os.path.realpath(sys.base_prefix)
    cmd = [
        "bwrap",
        *[
            x
            for d in dict.fromkeys(
                ("/usr", "/bin", "/sbin", "/lib", "/lib64", "/etc/ld.so.cache", base)
            )
            for x in ("--ro-bind-try", d, d)
        ],
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--tmpfs",
        "/tmp",
        "--ro-bind",
        str(work),
        "/work",
        "--chdir",
        "/work",
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--setenv",
        "PATH",
        "/usr/bin:/bin",
        "--setenv",
        "PYTHONHASHSEED",
        "0",
        "--setenv",
        "PYTHONUTF8",
        "1",
        "--",
    ]
    return (
        cmd
        if subprocess.run([*cmd, "/usr/bin/true"], capture_output=True).returncode == 0
        else None
    )


def made_with():
    v = subprocess.run(["bwrap", "--version"], capture_output=True, text=True).stdout.split()
    return f"Python in bubblewrap {v[-1] if v else '?'}, without internet or other files, Python {platform.python_version()}"


def go(code, args, files, seconds):
    """Run a program's text on these files, {place: where it is or its bytes}: (its exit code, what it printed, its errors)."""
    with tempfile.TemporaryDirectory() as d:
        work = Path(d) / "work"
        for place, what in {"program.py": code, **files}.items():
            f = work / place
            f.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(what, bytes):
                f.write_bytes(what)
            else:
                try:
                    os.link(what, f)
                except OSError:
                    shutil.copyfile(what, f)
        if not (cmd := space(work)):
            raise ValueError(HOW)
        import resource  # not on Windows, where the space above is missing too

        def limits():
            resource.setrlimit(resource.RLIMIT_FSIZE, (OUT, OUT))
            resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

        with (Path(d) / "out").open("w+b") as out, (Path(d) / "err").open("w+b") as err:
            try:
                r = subprocess.run(
                    [*cmd, os.path.realpath(sys.executable), "-I", "program.py", *args],
                    stdin=subprocess.DEVNULL,
                    stdout=out,
                    stderr=err,
                    timeout=seconds,
                    preexec_fn=limits,
                ).returncode
            except subprocess.TimeoutExpired:
                r = "time"
            out.seek(0)
            err.seek(0)
            return r, out.read(), err.read(1_000_000).decode("utf-8", "replace")


def crash(code, err):
    """What may be told of a crash on real data: the line and the kind of error. A message can hold a value, so it is left out."""
    if code == "time":
        return "it took more than 25 minutes. Fetch the files in several smaller lists, run it on each, and let another program put the results together"
    kind = re.findall(r"(?m)^(\w+)(?::|$)", err)
    line = re.findall(r'File "/work/program\.py", line (\d+)', err)
    kind = (
        kind[-1]
        if kind and isinstance(getattr(builtins, kind[-1], None), type)
        else "an error of its own"
    )
    return f"it stopped with {kind}" + (f" at line {line[-1]}" if line else "")


def files_of(root, inputs):
    """The files behind the inputs of a run: each saved file, and with a list of fetched files also those."""
    out = {}
    for x in inputs:
        if "/" not in x:
            continue
        f = root / x
        out[x] = f
        if f.suffix == ".csv" and f.read_bytes()[:20].startswith(b"file,address,sha256"):
            for r in csv.DictReader(io.StringIO(f.read_text(encoding="utf-8"))):
                g = root / r["file"]
                if re.fullmatch(r"files/[0-9a-f]{16}[\w.]*", r["file"]) and not g.exists():
                    raise ValueError(
                        f"{r['file']} isn't on this computer any more. `fetch` the same addresses again: if they still give the same files, the list keeps its name"
                    )
                if (
                    not re.fullmatch(r"files/[0-9a-f]{16}[\w.]*", r["file"])
                    or sha(g.read_bytes()) != r["sha256"]
                ):
                    raise ValueError(f"{r['file']} isn't what was fetched")
                out[r["file"]] = g
    return out


def main(root, program, *inputs):
    """One real run."""
    code, out, err = go((root / program).read_bytes(), inputs, files_of(root, inputs), 1500)
    if code:
        sys.exit(crash(code, err))
    sys.stdout.buffer.write(out)


# --- fetching --------------------------------------------------------------------------------------------------------

PIECE, LIMIT = 1 << 19, 1200  # after 20 minutes it stops and keeps what it has
EIGHT = threading.Semaphore(8)  # never more than eight connections at once


class Later(Exception):
    pass


def own(url):
    """Why this address can't be opened, or None. In the cloud the machine signs requests to GitHub in, and the project's own repository there holds the
    hidden values and the numbers that only the person may read. So its addresses are refused, and the API as a whole, which names repositories by number too."""
    if os.environ.get("ORGANUM_DOOR") != "mcp__door__":
        return None
    u = urllib.parse.urlsplit(unicodedata.normalize("NFKC", url))
    host, path = (u.hostname or "").rstrip(".").lower(), url
    while (plain := urllib.parse.unquote(path)) != path:
        path = plain
    if not re.search(r"(^|\.)(github\.com|githubusercontent\.com|github\.dev|github\.io)$", host):
        return None
    r = subprocess.run(
        ["git", "remote", "get-url", "origin"],
        cwd=os.environ.get("CLAUDE_PROJECT_DIR") or None,
        capture_output=True,
        text=True,
    )
    name = r.stdout.strip().rstrip("/").removesuffix(".git").rsplit("/", 1)[-1].lower()
    if (
        host.startswith("api.")
        or not name
        or name in re.split(r"[^\w.-]+", path.lower().replace(".git", " "))
    ):
        return "the project's own repository can't be opened from here, nor GitHub's API, since hidden values and the person's pages are kept there"
    return None


class _Hops(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if why := own(newurl):
            raise ValueError(why)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def web(request, timeout):
    """Every address that the AI asks for is opened here."""
    if why := own(request.full_url):
        raise ValueError(why)
    return urllib.request.build_opener(_Hops).open(request, timeout=timeout)


def fetch_all(root, addresses):
    """Fetch files in pieces and keep every piece, so that a slow connection only takes more time. Gives ({address: its place}, {address: why not}, whether time ran out)."""
    start, wait = time.monotonic(), root / ".organum" / "fetching"

    def ask(url, **h):
        return web(
            urllib.request.Request(
                url, headers={"User-Agent": "Mozilla/5.0 (research script)", **h}
            ),
            timeout=20,
        )

    def again(do):
        for i in range(8):
            if time.monotonic() - start > LIMIT:
                raise Later
            try:
                with EIGHT:
                    return do()
            except urllib.error.HTTPError as e:
                if e.code in (400, 401, 403, 404, 410):
                    raise
                last = e
            except OSError as e:
                last = e
            time.sleep(min(2**i, 15))
        raise last

    def body(r, most):
        got = bytearray()
        while x := r.read(1 << 14):
            got += x
            if len(got) > most:
                raise ValueError("it is larger than 2 GB")
            if time.monotonic() - start > LIMIT:
                raise Later
        return bytes(got)

    def one(url, pool):
        done = wait / f"{sha(url.encode())[:32]}.done"
        if done.exists() and (root / done.read_text()).exists():
            return done.read_text()

        def look():
            with ask(url, Range="bytes=0-0") as r:
                m = (
                    re.fullmatch(r"bytes 0-0/(\d+)", r.headers.get("Content-Range") or "")
                    if r.status == 206
                    else None
                )
                return int(m[1]) if m else None, r.headers.get("ETag") or r.headers.get(
                    "Last-Modified"
                ) or ""

        size, stamp = again(look)
        if size is None or size <= PIECE:

            def whole_():
                with ask(url) as r:
                    return body(r, 2 << 30)

            whole = again(whole_)
        else:
            if size > 2 << 30:
                raise ValueError("it is larger than 2 GB")
            here = wait / sha(f"{url} {size} {stamp}".encode())[:32]
            here.mkdir(parents=True, exist_ok=True)

            def piece(a):
                p, b = here / str(a), min(a + PIECE, size)
                if p.exists():
                    return

                def part():
                    with ask(
                        url,
                        Range=f"bytes={a}-{b - 1}",
                        **({"If-Range": stamp} if stamp and not stamp.startswith("W/") else {}),
                    ) as r:
                        if r.status != 206:
                            raise ValueError("it changed while it was fetched. Fetch it again")
                        got = body(r, PIECE)
                    if len(got) != b - a:
                        raise OSError("cut off")
                    q = p.with_suffix(".part")
                    q.write_bytes(got)
                    q.replace(p)

                again(part)

            list(pool.map(piece, range(0, size, PIECE)))
            whole = b"".join((here / str(a)).read_bytes() for a in range(0, size, PIECE))
            shutil.rmtree(here)
        end = re.search(r"((?:\.[A-Za-z]\w{0,7}){1,2})$", urllib.parse.urlparse(url).path)
        place = f"files/{sha(whole)[:16]}{end[1] if end else ''}"
        f = root / place
        f.parent.mkdir(exist_ok=True)
        f.write_bytes(whole)
        done.write_text(place)
        return place

    wait.mkdir(parents=True, exist_ok=True)
    got, bad, late = {}, {}, False
    with cf.ThreadPoolExecutor(8) as files, cf.ThreadPoolExecutor(8) as pieces:
        for u, w in {u: files.submit(one, u, pieces) for u in addresses}.items():
            try:
                got[u] = w.result()
            except Later:
                late = True
            except Exception as e:
                bad[u] = f"{type(e).__name__}: {e}"[:200]
    return got, bad, late
