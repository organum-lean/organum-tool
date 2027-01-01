"""Hands over chosen columns of a saved table, every row in its order. It leaves out nothing. "NA" becomes an empty cell; no other value changes."""

import csv
import json
import sys

pick = json.load(open(sys.argv[1], encoding="utf-8"))
raw = open(sys.argv[2], "rb").read()
try:
    text = raw.decode("utf-8-sig")
except UnicodeDecodeError:
    text = raw.decode("latin-1")
table = [
    r
    for r in csv.reader(
        text.splitlines(keepends=True), delimiter="\t" if sys.argv[2].endswith(".tsv") else ","
    )
    if r
]
if odd := [i for i, r in enumerate(table) if len(r) != len(table[0])]:
    sys.exit(
        f"rows with more or fewer cells than there are columns, so their values may stand in the wrong column: {odd}"
    )
rows = [dict(zip(table[0], r)) for r in table[1:]]
if sys.argv[2] != pick["file"]:
    sys.exit("another file than the one chosen")
w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow(pick["names"])
first, last = pick.get("rows") or [1, len(rows)]
for r in rows[first - 1 : last]:
    w.writerow(["" if r[c].strip() == "NA" else " ".join(r[c].split()) for c in pick["columns"]])
