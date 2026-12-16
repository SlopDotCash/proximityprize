"""Check: for |A| = |B| the cross-ratio unit u = Z_A(z^x) Z_B(z^y) / (Z_A(z^y) Z_B(z^x)) is real
(sigma_{-1} u = u exactly), so delta = Z_A(z^x)Z_B(z^y) - Z_A(z^y)Z_B(z^x) in P_g implies delta in P_{g^{-1}}
for ANY configuration (not only pencils).  Exact check in Z[zeta_n] on random configurations, and
p^2 | N(delta) on accidental pencils."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: real_unit_check.py")

import random, json
import sys as _sys
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        _rows = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: real_unit_check.py (run from the directory containing scan16_a.json: {_error})")
if not isinstance(_rows, list) or not any(
        isinstance(_r, dict) and _r.get('acc_classes') for _r in _rows):
    _sys.exit("usage: real_unit_check.py (scan16_a.json must be a list of rows with acc_classes)")
from common import *
from invariants import vp
random.seed(3)
for n in [16, 32]:
    cyc = Cyc(n)
    for trial in range(200):
        d = random.randint(2, n // 3)
        perm = random.sample(range(n), 2 * d + 2)
        A, B, x, y = perm[:d], perm[d:2*d], perm[2*d], perm[2*d+1]
        def Z(S, t):
            v = cyc.mono(0)
            for s in S: v = cyc.mul(v, cyc.sub(cyc.mono(t), cyc.mono(s)))
            return v
        num = cyc.mul(Z(A, x), Z(B, y)); den = cyc.mul(Z(A, y), Z(B, x))
        # u real  <=>  num * sigma(den) == sigma(num) * den
        assert cyc.mul(num, cyc.sigma(den, -1)) == cyc.mul(cyc.sigma(num, -1), den)
    print(f"n={n}: sigma_-1(u) = u exactly for 200 random equal-size configurations")
# p^2 | N(delta) on the accidental n=16 pencils
cyc = Cyc(16); cnt = 0
for r in _rows:
    for cl in r['acc_classes']:
        A, B, C = [tuple(S) for S in cl]; x, y = C[0], C[1]
        def Z(S, t):
            v = cyc.mono(0)
            for s in S: v = cyc.mul(v, cyc.sub(cyc.mono(t), cyc.mono(s)))
            return v
        delta = cyc.sub(cyc.mul(Z(A, x), Z(B, y)), cyc.mul(Z(A, y), Z(B, x)))
        N = cyc.norm(delta)
        assert vp(abs(N), r['p']) >= 2
        cnt += 1
print(f"v_p(N(delta)) >= 2 for all {cnt} accidental n=16 classes")
