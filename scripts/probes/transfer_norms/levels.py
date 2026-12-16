"""Two-prime principle at every level.  Case I: E_i := (z^{sA}-z^{sB})(e_i(C)-e_i(B)) - (z^{sC}-z^{sB})(e_i(A)-e_i(B)),
i = 1..d-1 (E_1 = -nu_+ up to sign).  E is a pencil at P_g iff all E_i in P_g.  Check, for every
accidental Case-I class, the set J(E_i) of primes P_{g^k} containing E_i."""
import sys
from row_inputs import read_rows, check_class
from collections import Counter
from common import *
if len(sys.argv) != 5:
    sys.exit("usage: levels.py n d p ROWS_JSON")
try:
    n, d, p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
except ValueError:
    sys.exit("n, d and p must be integers")
fn = sys.argv[4]
if n < 2 or n & (n - 1):
    sys.exit("n must be a power of two >= 2")
if d < 2 or 3 * d > n:
    sys.exit("d must satisfy 2 <= d and 3d <= n: levels i = 1..d-1 are empty otherwise and three disjoint fibres cannot fit")
if p < 3 or not is_probable_prime(p):
    sys.exit("p must be an odd prime")
if (p - 1) % n:
    sys.exit("n must divide p - 1 for mu_n to live in F_p")
rows = read_rows(fn)
cyc = Cyc(n)
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
if g is None:
    sys.exit("no element of order n found in F_p")
for row in rows:
    if row.get("case") not in ("I", "II"):
        sys.exit("expected a case I or II row")
    if row["case"] == "I":
        check_class(row.get("cls"), n, d, p, g)
        if len({sum(fibre) % n for fibre in row["cls"]}) != 3:
            sys.exit("case I requires three distinct products")

if not any(row["case"] == "I" for row in rows):
    sys.exit(f"no Case-I rows in {fn}: nothing to check")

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
