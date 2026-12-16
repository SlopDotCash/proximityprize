"""Analyse the output of penc (n, d, p): canonical classes and invariants."""

import sys as _sys

if len(_sys.argv) < 5 or (__name__ == "__main__" and len(_sys.argv) > 5):
    _sys.exit("usage: analyze_c.py N D P FN")

import sys, json, math
from collections import Counter
from common import *
from invariants import invariants
try:
    n, d, p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
except ValueError:
    sys.exit("usage: analyze_c.py N D P FN")
fn = sys.argv[4]
if (n < 4 or n & (n - 1) or d < 1 or 3 * d > n
        or (p - 1) % n or not is_probable_prime(p)):
    sys.exit("usage: analyze_c.py N D P FN")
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
classes = sorted(classes)
stats = Counter()
rows = []
maxsq = 0
for cl in classes:
    A, B, C = cl
    char0 = is_char0_pencil(cyc, A, B, C)
    inv = invariants(p, n, g, A, B, C, cyc, want_T=True)
    key = (char0, inv['e0'], inv['einf'], inv['case'], tuple(inv['J_nu']) if not inv['nu_zero_char0'] else 'nu=0',
           inv['vp_N_nu'], tuple(inv['J_theta']) if not inv['theta_zero_char0'] else 'th=0', tuple(inv['T']), inv['lam_cyclotomic'])
    stats[key] += 1
    if inv['N_nu']:
        maxsq = max(maxsq, math.isqrt(abs(inv['N_nu'])))
    rows.append(dict(cls=cl, char0=char0, **{k: v for k, v in inv.items() if k != 'N_nu'}, N_nu=str(inv['N_nu'])))
print(f"n={n} d={d} p={p} g={g} classes={len(classes)}")
for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
    print(v, "char0=%s e0=%s einf=%s case=%s Jnu=%s vpN=%s Jtheta=%s T=%s lamcyc=%s" % k)
print("max sqrt|N(nu)| over Case-I classes with nu != 0:", maxsq)
json.dump(rows, open(fn.replace('.txt', '_inv.json'), 'w'))
