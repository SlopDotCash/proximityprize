"""Symmetry types of the accidental (32, 6) pencils at the larger primes (note section 6.1).

For each accidental class (from census_32_6.jsonl), list the dihedral symmetries x -> c/x
(exponent i -> c - i) and x -> zeta x (i -> i + s) that permute the three fibres, with the induced
permutation.  Type "fibrewise reflection": some i -> c - i fixes all three fibres, so phi factors
through the degree-2 map x -> x + g^c/x.  Type "swap": a symmetry exchanges two fibres and fixes the
third (the inversion family of the identities report).
Usage: python3 accident_symmetry.py [pmin]
"""
import json
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
# Extra arguments were silently dropped and a non-numeric pmin
# tracebacked; refuse both before reading the census.
if len(sys.argv) > 2:
    sys.exit("usage: accident_symmetry.py [pmin]")
if len(sys.argv) > 1 and not (sys.argv[1].isascii() and sys.argv[1].isdigit()):
    sys.exit("usage: accident_symmetry.py [pmin]")
try:
    pmin = int(sys.argv[1]) if len(sys.argv) > 1 else 577
except ValueError:
    sys.exit(f"pmin must be an integer, got {sys.argv[1]!r}")
n = 32
rows = []
_census = os.path.join(here, "census_32_6.jsonl")
_opener = (lambda: open(_census)) if os.path.exists(_census) else (lambda: __import__("gzip").open(_census + ".gz", "rt"))
try:
    _lines = _opener()
except OSError as error:
    sys.exit(f"cannot read census {_census}: {error}")
for line in _lines:
    r = json.loads(line)
    if r["p"] < pmin:
        continue
    T = [frozenset(S) for S in r["T"]]
    syms = []
    for c in range(n):
        img = [frozenset((c - x) % n for x in S) for S in T]
        if set(img) == set(T):
            perm = tuple(T.index(I) for I in img)
            syms.append(("refl c=%d" % c, perm))
    for s in range(1, n):
        img = [frozenset((x + s) % n for x in S) for S in T]
        if set(img) == set(T):
            syms.append(("rot s=%d" % s, tuple(T.index(I) for I in img)))
    kind = []
    if any(perm == (0, 1, 2) and name.startswith("refl") for name, perm in syms):
        kind.append("fibrewise reflection")
    if any(sorted(perm) == [0, 1, 2] and sum(perm[i] != i for i in range(3)) == 2 for name, perm in syms):
        kind.append("swap")
    rows.append((r["p"], "caseII" if r["caseII"] else "caseI", kind or ["none"], syms))
counts = {}
for p, case, kind, syms in rows:
    key = (p, "+".join(kind))
    counts[key] = counts.get(key, 0) + 1
for key in sorted(counts):
    print("p=%d type=%s classes=%d" % (key[0], key[1], counts[key]))
