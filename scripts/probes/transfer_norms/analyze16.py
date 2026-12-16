import sys, math
from row_inputs import read_rows, check_class
from common import *
from invariants import invariants
n = 16
cyc = Cyc(n)
if len(sys.argv) < 2:
    sys.exit("usage: analyze16.py ROWS_JSON [ROWS_JSON ...]")
rows = [row for filename in sys.argv[1:] for row in read_rows(filename)]
for r in rows:
    if not isinstance(r.get("acc_classes"), list):
        sys.exit("each row must have an acc_classes list")
    if not r["acc_classes"]:
        continue
    if any(type(r.get(key)) is not int for key in ("p", "d", "g")):
        sys.exit("a row with acc_classes must carry integer p, d and g")
    p, d, g = r["p"], r["d"], r["g"]
    if d < 1 or 3 * d > n or (p - 1) % n or not is_probable_prime(p):
        sys.exit("expected 1 <= 3d <= n and a prime p congruent to 1 mod n")
    if not 0 < g < p or pow(g, n // 2, p) != p - 1:
        sys.exit(f"g must have order {n} modulo p")
    for cls in r["acc_classes"]:
        check_class(cls, n, d, p, g)
if not any(r["acc_classes"] for r in rows):
    sys.exit("no acc_classes in the given rows: nothing to analyse")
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
