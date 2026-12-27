"""One fingerprint of the compiled Mathlib and what it is built on: every file Lean loads, by name and content."""
import hashlib, sys
from pathlib import Path
root, all_ = Path(sys.argv[1]), []
for pkg in sorted(p for p in root.iterdir() if p.is_dir()):
    lib = pkg / ".lake" / "build" / "lib" / "lean"
    for f in lib.rglob("*"):
        if f.is_file() and f.suffix not in (".trace", ".hash", ".ilean"): all_.append((pkg.name + "/" + f.relative_to(lib).as_posix(), hashlib.file_digest(open(f, "rb"), "sha256").hexdigest()))
all_.sort()
print(len(all_), hashlib.sha256("".join(f"{n} {h}\n" for n, h in all_).encode()).hexdigest())
from collections import Counter
print(Counter("".join(Path(n).suffixes[-2:]) if n.count(".") > 1 else Path(n).suffix for n, _ in all_).most_common(12))
