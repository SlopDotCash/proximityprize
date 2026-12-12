import json, sys, math
from common import *
from invariants import invariants
n = 16
cyc = Cyc(n)
if len(sys.argv) < 2:
    sys.exit("usage: analyze16.py ROWS_JSON [ROWS_JSON ...]")
import os
rows = []
for fn in sys.argv[1:]:
    if not os.path.isfile(fn):
        sys.exit(f"not a file: {fn}")
    loaded = json.load(open(fn))
    if not isinstance(loaded, list):
        sys.exit(f"{fn}: expected a JSON list of rows")
    rows += loaded
for r in rows:
    if not isinstance(r, dict) or not isinstance(r.get('acc_classes'), list):
        sys.exit(f"each row must be an object with an acc_classes list: {r!r}")
    if r['acc_classes'] and not {'p', 'd', 'g'} <= set(r):
        sys.exit(f"row with acc_classes must carry p, d and g: {r!r}")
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
