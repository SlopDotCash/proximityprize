"""Accidental Case-II pencils whose two-prime element theta vanishes in characteristic 0:
which element explains them?  epsilon_i := (pi_A - pi_B)(e_i(C) - e_i(B)) - (pi_C - pi_B)(e_i(A) - e_i(B))
(elimination of alpha between the X^{d-1} and X^{d-i} coefficients)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: deeper_cert.py")

import json
from common import *
from invariants import invariants, vp
n = 16; cyc = Cyc(n)
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        rows = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: deeper_cert.py (run from the directory containing scan16_a.json: {_error})")
if not isinstance(rows, list) or not rows:
    _sys.exit("usage: deeper_cert.py (scan16_a.json must be a non-empty list of scan rows)")
def esym(cyc, X, i):
    coeffs = poly_from_roots_cyc(cyc, X)   # low->high, monic degree d: coefficient of X^{d-i} is (-1)^i e_i
    d = len(X)
    c = coeffs[d - i]
    return c if i % 2 == 0 else cyc.scal(-1, c)
for r in rows:
    p, d, g = r['p'], r['d'], r['g']
    for cl in r['acc_classes']:
        A, B, C = [tuple(S) for S in cl]
        inv = invariants(p, n, g, A, B, C, cyc, want_T=False)
        if inv['case'] != 'II' or not inv['theta_zero_char0']:
            continue
        a = cyc.sub(cyc.from_exps(A), cyc.from_exps(B)); c = cyc.sub(cyc.from_exps(C), cyc.from_exps(B))
        print(f"p={p} d={d} {A}|{B}|{C}: pi_A-pi_B zero? {cyc.is_zero(a)}; alpha={inv['alpha']}")
        for i in range(2, d):
            eps = cyc.sub(cyc.mul(a, cyc.sub(esym(cyc, C, i), esym(cyc, B, i))), cyc.mul(c, cyc.sub(esym(cyc, A, i), esym(cyc, B, i))))
            if cyc.is_zero(eps):
                print(f"   eps_{i} = 0 in char 0"); continue
            J = [k for k in range(1, n, 2) if cyc.evalp(eps, pow(g, k, p), p) == 0]
            N = cyc.norm(eps)
            print(f"   eps_{i}: J={J}, |N|={abs(N)}, v_p(N)={vp(abs(N), p)}")
