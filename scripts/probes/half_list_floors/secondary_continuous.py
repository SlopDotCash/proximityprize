#!/usr/bin/env python3
"""Continuous (large secondary order) form of the quotient secondary inequality at rate 1/2 with the
ordinary mean-contact estimate E[o] <= 1 + (D - 1/2)/s (occupancy variance -> 0 near Johnson).

Normalised weights X:1/n, Y:1/2, V:1/2; secondary order r -> infinity with derivative cap h = eta r.
Per unit r^2 the source gain is D*(2 s eta - eta^2/2) + v*(2 s - eta)^2/4 and the condition cost is
v*(1/2 - eta + eta^2) + (eta - eta^2/2)*E[o]  (from S(w,h) ~ [a^3-(a-h)^3]/12, C(r,h) ~ h r^2/2 - r h^2/2 + h^3/3).
For each factor weight D we report whether some eta in (0, 2s) makes the gain exceed the cost.
This is the reason the light-factor lemma (D <= s + 1/2) and the ordinary secondary leave a gap for
v = 1 near Johnson.  Exact rational endpoints are not claimed: this is a COMPUTED heuristic map."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: secondary_continuous.py")
import math
def margin(D, v, s, eta):
    Eo = 1 + (D - 0.5)/s
    gain = D*(2*s*eta - eta**2/2) + v*(2*s - eta)**2/4
    cost = v*(0.5 - eta + eta**2) + (eta - eta**2/2)*Eo
    return gain - cost
def best(D, v, s):
    return max(margin(D, v, s, k*2*s/4000) for k in range(1, 4000))
for s in [1/math.sqrt(2), 0.7025, 0.70]:
    print(f"s = {s:.5f} (s^2 - 1/2 = {s*s-0.5:+.5f})")
    for v in (1, 2):
        Ds = [x/100 for x in range(51, 801)]
        ok = [D for D in Ds if best(D, v, s) > 0]
        bad = [D for D in Ds if best(D, v, s) <= 0]
        lo = min(ok) if ok else None
        print(f"   v={v}: ordinary secondary succeeds for D >= {lo}  (fails on {len(bad)} grid points; "
              f"max failing D = {max(bad) if bad else None})")
    print(f"   light-factor lemma (unique continuation) covers D <= s + 1/2 = {s + 0.5:.4f}")
