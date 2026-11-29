"""Two-prime principle at every level.  Case I: E_i := (z^{sA}-z^{sB})(e_i(C)-e_i(B)) - (z^{sC}-z^{sB})(e_i(A)-e_i(B)),
i = 1..d-1 (E_1 = -nu_+ up to sign).  E is a pencil at P_g iff all E_i in P_g.  Check, for every
accidental Case-I class, the set J(E_i) of primes P_{g^k} containing E_i."""
import json, sys
from collections import Counter
from common import *
n, d, p, fn = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
cyc = Cyc(n)
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
rows = json.load(open(fn))
def esym(X, i):
    coeffs = poly_from_roots_cyc(cyc, X); c = coeffs[len(X) - i]
    return c if i % 2 == 0 else cyc.scal(-1, c)
stat = Counter(); extra = Counter()
for r in rows:
    if r['case'] != 'I': continue
    A, B, C = [tuple(S) for S in r['cls']]
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    kA = cyc.sub(cyc.mono(sA), cyc.mono(sB)); kC = cyc.sub(cyc.mono(sC), cyc.mono(sB))
    for i in range(1, d):
        Ei = cyc.sub(cyc.mul(kA, cyc.sub(esym(C, i), esym(B, i))), cyc.mul(kC, cyc.sub(esym(A, i), esym(B, i))))
        J = tuple(k for k in range(1, n, 2) if cyc.evalp(Ei, pow(g, k, p), p) == 0)
        z = cyc.is_zero(Ei)
        stat[(i, 'zero' if z else ('pm1' if {1, n-1} <= set(J) else 'MISSING'))] += 1
        if not z: extra[i] += len(J) - 2
print(f"n={n} d={d} p={p}: Case-I classes={sum(1 for r in rows if r['case']=='I')}")
for k, v in sorted(stat.items()): print("  E_%d: %s -> %d" % (k[0], k[1], v))
print("  extra (non +-1) memberships per level:", dict(extra), " random expectation per level ~", round((n/2-2)/p * sum(1 for r in rows if r['case']=='I'), 1))
