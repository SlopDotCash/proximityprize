#!/usr/bin/env python3
"""Emit the Lean data tables of SponsorRegimeCeilings.lean and recheck every constant with the
exact formulas the kernel evaluates (type-reduced pair sum, Kronecker digits, min(cost, 5))."""
import os
import sys
if len(sys.argv) > 3:
    sys.exit("usage: gen_lean_tables.py [TABLES_OUT [DECODE_OUT]]")
_outputs = sys.argv[1:]
_protected = {os.path.realpath(__file__),
              os.path.realpath(os.path.join(os.path.dirname(__file__),
                                            "gen_flat_data.py"))}
for _path in _outputs:
    if (not _path or _path.endswith(os.sep) or os.path.islink(_path)
            or (os.path.lexists(_path) and (not os.path.isfile(_path)
                                             or os.stat(_path).st_nlink > 1))):
        sys.exit(f"output path must be a file: {_path!r}")
    if os.path.realpath(_path) in _protected:
        sys.exit(f"output path would overwrite the generator source: {_path}")
    _parent = os.path.dirname(_path) or "."
    if not os.path.isdir(_parent) or not os.access(_parent, os.W_OK):
        sys.exit(f"output parent directory is not writable: {_parent}")
    if os.path.lexists(_path) and not os.access(_path, os.W_OK):
        sys.exit(f"output file is not writable: {_path}")
if len(_outputs) == 2 and os.path.realpath(_outputs[0]) == os.path.realpath(_outputs[1]):
    sys.exit("the two output paths must differ: the decode table would "
             "overwrite the data tables")
from math import log2
from itertools import product
from gen_flat_data import STATES, TYPES, mults, size, COST, BIG

B = 2 ** 150
L = 256
B2 = 2 ** 64
MBALL = 4


def typ(m):
    return TYPES.index(tuple(mults(m)[:3]))


def tsize(t):
    xp, c1, c2 = TYPES[t]
    return xp + c1 + c2 + 2 * (3 - xp - c1) + 2 * (3 - xp - c2)


def trip(t1, t2):
    a, b = TYPES[t1], TYPES[t2]
    return (a[1] + 2 - a[2], b[1] + 2 - b[2], a[0] + 2 - b[0])


def costtab(A, Bv, C):
    return COST.get((A - 2, Bv - 2, C - 2), BIG)


def cost5(tr):
    return min(costtab(*tr), 5)


count = [sum(1 for m in STATES if typ(m) == t) for t in range(17)]
assert sum(count) == 272
for m in STATES:
    assert size(m) == tsize(typ(m))
Q = sum(count[t1] * count[t2] * B ** (tsize(t1) + tsize(t2) + L * cost5(trip(t1, t2)))
        for t1 in range(17) for t2 in range(17))
Q9 = Q ** 9
N = sum((Q9 // B ** (128 + L * c)) % B for c in range(MBALL + 1))
P = sum(B2 ** cost5((A, Bv, C)) for A in range(5) for Bv in range(5) for C in range(5))
P9 = P ** 9
ND = sum((P9 // B2 ** c) % B2 for c in range(MBALL + 1))
print("N =", N, f"(2^{log2(N):.4f})")
print("ND =", ND)
assert N == 51421584063013983279802427472414605574144
assert ND == 225037
assert 256 * (2 ** 127 + 2 ** 124) < N
assert (2 * ND) * 9 <= 2 ** 22 < (2 * ND) * 10
# exponent identities for the anchor -1 (own leaf exponents + sibling P count = E)
def E(j, side, tr):
    A, Bv, C = tr
    if side == 0:
        return 7 - A - C if j < 2 else 3 + A - C
    return 3 + C - Bv if j < 2 else Bv + C - 1
for t1 in range(17):
    for t2 in range(17):
        x, y = TYPES[t1], TYPES[t2]
        g1x, g2x = 3 - x[0] - x[1], 3 - x[0] - x[2]
        g1y, g2y = 3 - y[0] - y[1], 3 - y[0] - y[2]
        own0 = [x[2] + g1x, x[2] + g1x, x[1] + g2x, x[1] + g2x]
        own1 = [y[2] + g1y, y[2] + g1y, y[1] + g2y, y[1] + g2y]
        tr = trip(t1, t2)
        for j in range(4):
            assert own0[j] + y[0] == E(j, 0, tr) >= 0
            assert own1[j] + x[0] == E(j, 1, tr) >= 0
print("exponent identities ok")

out = []
out.append("/-- The 272 oriented states of a depth-2 block, as bit masks over the 14 roles. -/")
out.append("def stateMask : Fin 272 → ℕ := ![" + ", ".join(map(str, STATES)) + "]")
out.append("")
out.append("/-- The type `(x_P, x_C1, x_C2)` of each state, as an index into `typeP`, `typeC1`, `typeC2`. -/")
out.append("def typeOf : Fin 272 → Fin 17 := ![" + ", ".join(str(typ(m)) for m in STATES) + "]")
out.append("")
out.append("def typeP : Fin 17 → ℕ := ![" + ", ".join(str(t[0]) for t in TYPES) + "]")
out.append("def typeC1 : Fin 17 → ℕ := ![" + ", ".join(str(t[1]) for t in TYPES) + "]")
out.append("def typeC2 : Fin 17 → ℕ := ![" + ", ".join(str(t[2]) for t in TYPES) + "]")
out.append("/-- Number of oriented states of each type. -/")
out.append("def typeCount : Fin 17 → ℕ := ![" + ", ".join(map(str, count)) + "]")
out.append("")
rows = []
for A in range(5):
    plane = []
    for Bv in range(5):
        plane.append("![" + ", ".join(str(costtab(A, Bv, C)) for C in range(5)) + "]")
    rows.append("![" + ", ".join(plane) + "]")
out.append("/-- Integer cost of a d-triple `(d1 + 2, d2 + 2, delta + 2)` (99 = does not occur). -/")
out.append("def costTab : Fin 5 → Fin 5 → Fin 5 → ℕ := ![" + ",\n  ".join(rows) + "]")
open(sys.argv[1] if len(sys.argv) > 1 else "/dev/stdout", "w").write("\n".join(out) + "\n")

# decode table: exponent j -> role
def pair_param(i):
    return 2 * i + 1 if i < 8 else 8
def block_param(i, s):
    return pair_param(i) if s == 0 else 32 - pair_param(i)
def role_exp(c, k):
    return [4*c, 256-4*c, 2*c, 256-2*c, 128-2*c, 128+2*c, c, 256-c, 128-c, 128+c, 64-c, 192+c, 64+c, 192-c][k]
dec = {}
for i in range(9):
    for s in range(2):
        for k in range(14):
            e = role_exp(block_param(i, s), k)
            assert e not in dec and e not in (0, 64, 128, 192)
            dec[e] = f".inl ⟨({i}, {s}), {k}⟩"
dec[192] = ".inr ()"
entries = [dec.get(j, ".inr ()") for j in range(256)]
lines = []
for r in range(0, 256, 8):
    lines.append("  " + ", ".join(entries[r:r+8]))
decl = "/-- Exponent to role (non-role exponents map to the top role). -/\ndef decodeList : List Role := [\n" + ",\n".join(lines) + "]\n"
open(sys.argv[2] if len(sys.argv) > 2 else "/dev/stdout", "w").write(decl)
