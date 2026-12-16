"""Independent check of n = 64 accidental pencils listed (as hex masks) by a parallel note:
verify pencil-ness with our own code, then compute invariants (ramification, case, J(nu_+), v_p N, T)."""

import sys as _sys

if len(_sys.argv) < 3 or (__name__ == "__main__" and len(_sys.argv) > 3):
    _sys.exit("usage: check64.py FN P")

import sys
from common import *
from invariants import invariants, is_pencil_p
n = 64; cyc = Cyc(n)
fn = sys.argv[1]
try:
    p = int(sys.argv[2])
except ValueError:
    sys.exit("usage: check64.py FN P")
if (p - 1) % 64 or not is_probable_prime(p):
    sys.exit("usage: check64.py FN P")
seen = set()
try:
    with open(fn) as source:
        lines = source.readlines()
except OSError as error:
    sys.exit(f"cannot read {fn}: {error}")
for line in lines:
    if not line.startswith("SOL"): continue
    ms = [int(x, 16) for x in line.split()[1:4]]
    tr = tuple(tuple(e for e in range(n) if m >> e & 1) for m in ms)
    key = dihedral_canon(tr, n)
    if key in seen: continue
    seen.add(key)
    A, B, C = tr
    for h in range(2, p):
        gg = pow(h, (p - 1) // n, p)
        if pow(gg, n // 2, p) != 1:
            g = gg; break
    # the parallel note may use another generator: find one for which this is a pencil
    gs = [pow(g, k, p) for k in range(1, n, 2)]
    ok = [gg for gg in gs if is_pencil_p(p, n, gg, A, B, C)]
    if not ok:
        print("not a pencil for any generator:", tr); continue
    g0 = ok[0]
    inv = invariants(p, n, g0, A, B, C, cyc, want_T=True)
    print(f"p={p} d={len(A)} sizes={[len(A),len(B),len(C)]} e0={inv['e0']} einf={inv['einf']} case={inv['case']} "
          f"J(nu)={inv['J_nu']} vp(N(nu))={inv['vp_N_nu']} T={inv['T']} lam_cyc={inv['lam_cyclotomic']} char0_nu0={inv['nu_zero_char0']}")
if not seen:
    sys.exit(f"no SOL records in {fn}: nothing to check")
