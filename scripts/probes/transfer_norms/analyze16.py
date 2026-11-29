import json, sys, math
from common import *
from invariants import invariants
n = 16
cyc = Cyc(n)
rows = []
for fn in sys.argv[1:]:
    rows += json.load(open(fn))
for r in rows:
    if not r['acc_classes']:
        continue
    p, d, g = r['p'], r['d'], r['g']
    for cls in r['acc_classes']:
        A, B, C = [tuple(S) for S in cls]
        inv = invariants(p, n, g, A, B, C, cyc)
        Nn = inv['N_nu']
        twoprime = None if Nn is None else (abs(Nn) >= p*p)
        print(f"p={p} d={d} {A}|{B}|{C} e0={inv['e0']} einf={inv['einf']} case={inv['case']} lam_cyc={inv['lam_cyclotomic']} "
              f"alpha={inv['alpha']} smallrat={inv['small_rational_alpha']} nu0={inv['nu_zero_char0']} Jnu={inv['J_nu']} "
              f"|N(nu)|={abs(Nn) if Nn is not None else 0} vp={inv['vp_N_nu']} sqrt|N|={math.isqrt(abs(Nn)) if Nn else 0} "
              f"theta0={inv['theta_zero_char0']} Jth={inv['J_theta']} T={inv['T']}", flush=True)
