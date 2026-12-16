"""Exact Galois-transport set:  T(C) = intersection over i of J(E_i)  (Case I),
and the char-0 vanishing pattern Z(E) = {i : E_i = 0 in Z[zeta]}, over all Case-I classes of a penc output."""

import sys as _sys

if len(_sys.argv) < 5 or (__name__ == "__main__" and len(_sys.argv) > 5):
    _sys.exit("usage: tformula.py N D P FN")

import sys
from collections import Counter
from common import *
from invariants import is_pencil_p
try:
    n, d, p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
except ValueError:
    sys.exit("usage: tformula.py N D P FN")
fn = sys.argv[4]
if (n < 4 or n & (n - 1) or d < 1 or 3 * d > n
        or (p - 1) % n or not is_probable_prime(p)):
    sys.exit("usage: tformula.py N D P FN")
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
cyc = Cyc(n)
classes = set()
try:
    with open(fn) as source:
        lines = source.readlines()
except OSError as error:
    sys.exit(f"cannot read {fn}: {error}")
for line in lines:
    if not line.strip(): continue
    ms = [int(x, 16) for x in line.split()]
    classes.add(dihedral_canon(tuple(tuple(e for e in range(n) if m >> e & 1) for m in ms), n))
def esym(coeffs, d, i):
    c = coeffs[d - i]
    return c if i % 2 == 0 else cyc.scal(-1, c)
if not classes:
    sys.exit(f"no classes in {fn}: nothing to analyse")
pat = Counter(); mism = 0; checked = 0
for (A, B, C) in sorted(classes):
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    if len({sA, sB, sC}) < 3: continue
    PA, PB, PC = (poly_from_roots_cyc(cyc, X) for X in (A, B, C))
    kA = cyc.sub(cyc.mono(sA), cyc.mono(sB)); kC = cyc.sub(cyc.mono(sC), cyc.mono(sB))
    Js = []; Z = []
    for i in range(1, d):
        Ei = cyc.sub(cyc.mul(kA, cyc.sub(esym(PC, d, i), esym(PB, d, i))), cyc.mul(kC, cyc.sub(esym(PA, d, i), esym(PB, d, i))))
        if cyc.is_zero(Ei): Z.append(i); continue
        Js.append(set(k for k in range(1, n, 2) if cyc.evalp(Ei, pow(g, k, p), p) == 0))
    Tf = set(range(1, n, 2))
    for J in Js: Tf &= J
    T = set(k for k in range(1, n, 2) if is_pencil_p(p, n, g, tuple(k*a % n for a in A), tuple(k*b % n for b in B), tuple(k*c % n for c in C)))
    checked += 1
    if T != Tf: mism += 1
    pat[(tuple(Z), len(T))] += 1
print(f"n={n} d={d} p={p}: Case-I classes {checked}; T == cap_i J(E_i) fails in {mism} cases")
for k, v in sorted(pat.items()): print("  zero levels", k[0], " |T| =", k[1], " ->", v)
