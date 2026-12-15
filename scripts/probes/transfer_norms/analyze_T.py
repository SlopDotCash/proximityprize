"""Fast pass over penc output: canonical classes, ramification, case, Galois-transport set T,
primes containing nu_+ (no norms).  Prints classes with T != {1,-1} in full."""

import sys as _sys

if len(_sys.argv) < 5 or (__name__ == "__main__" and len(_sys.argv) > 5):
    _sys.exit("usage: analyze_T.py N D P FN")

import sys
from collections import Counter
from common import *
from invariants import pencil_coeffs, ram_inf, ram_0, nu_plus, is_pencil_p
try:
    n, d, p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
except ValueError:
    sys.exit("usage: analyze_T.py N D P FN")
fn = sys.argv[4]
if (n < 4 or n & (n - 1) or d < 1 or 3 * d > n
        or (p - 1) % n or not is_probable_prime(p)):
    sys.exit("usage: analyze_T.py N D P FN")
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1:
        g = gg; break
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
    tr = tuple(tuple(e for e in range(n) if m >> e & 1) for m in ms)
    classes.add(dihedral_canon(tr, n))
if not classes:
    sys.exit(f"no classes in {fn}: nothing to analyse")
stats = Counter()
for cl in sorted(classes):
    A, B, C = cl
    pts, ZA, ZB, ZC = pencil_coeffs(p, n, g, A, B, C)
    e_inf = ram_inf(ZA, ZB, p, d); e_0 = ram_0(ZA, ZB, p)
    s = {sum(A) % n, sum(B) % n, sum(C) % n}
    case = 'I' if len(s) == 3 else 'II'
    T = tuple(k for k in range(1, n, 2) if is_pencil_p(p, n, g, tuple(k*a % n for a in A), tuple(k*b % n for b in B), tuple(k*c % n for c in C)))
    nu = nu_plus(cyc, A, B, C)
    Jn = tuple(k for k in range(1, n, 2) if cyc.evalp(nu, pow(g, k, p), p) == 0) if not cyc.is_zero(nu) else 'nu=0'
    char0 = is_char0_pencil(cyc, A, B, C) if T == tuple(range(1, n, 2)) else False
    stats[(char0, e_0, e_inf, case, T == (1, n-1))] += 1
    if T != (1, n - 1):
        print("T != {+-1}:", cl, "T=", T, "e0,einf=", e_0, e_inf, "case", case, "J(nu)=", Jn, "char0=", char0, flush=True)
print(f"n={n} d={d} p={p}: classes={len(classes)}")
for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
    print(v, "char0=%s e0=%s einf=%s case=%s T=={+-1}:%s" % k)
