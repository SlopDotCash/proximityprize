#!/usr/bin/env python3
"""Independent re-evaluation of the P2 middle-weight LP certificate of
eighth-list-quadratic-coefficient-contacts.md, using my own N(w,h), C(r,h) and residual maximisation,
with the dual multipliers published in the repository verifier (certificate data)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: indep_p2_middle.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
n = 2**30; d = n//8 - 1
t = -((-679*n)//2000); s = F(t, n); R = F(d, n)
r = 6000
primary = 10*t; b = (primary - 1)//(d - 1); L = n//8
def N(w, h):
    tot = 0
    for c in range(h + 1):
        room = w - (d - 1)*c
        if room <= 0: break
        k = -((-room)//d)  # ceil(room/d) values of b with room - d b > 0
        tot += k*room - d*k*(k - 1)//2
    return tot
@lru_cache(None)
def C(rr, h):
    if rr <= 0: return 0
    return (h + 1)*rr*(rr + 1)//2 - sum(max(0, 2*bb + 1 - rr)*max(0, bb + h + 1 - rr) for bb in range(rr))
def phi(j, o):
    i = 0
    while j + i + min(i, 2) < o: i += 1
    return i
ROWS = [
    [(-788,0,5000,0,419)],
    [(-1188,0,5000,0,329,301)],
    [(-1247,0,5000,0,1,297,858), (-535,0,1589,0,100,0,466)],
    [(-1298,0,5343,0,0,298,896,0), (-829,0,1455,0,137,291,380,0), (-461,1142,0,0,150,280,0,0)],
    [(-886,0,1376,0,174,263,380,0,0)],
]
M0 = L - 2*b*b
var = R - s*s + (s - R)/M0
svar = R - s*s + (2*s - R)/M0
def bias(a, omax, u):
    m, bv, jv, vv, top, *cs = u
    best = None
    for o in range(omax + 1):
        quad = bv + jv + (jv/3 if o <= 1 else 0)
        lin = m - 2*s*(bv + jv) + vv*o + sum(c*phi(k, o) for k, c in enumerate(cs))
        const = o + m*s - (bv + jv)*s*s - top*phi(a, o)
        if quad == 0:
            cands = [F(0), F(1)]
        else:
            pv = -lin/(2*quad)
            cands = [F(0), F(1)] + ([pv] if 0 < pv < 1 else [])
        val = max(const - p*lin - p*p*quad for p in cands)
        best = val if best is None else max(best, val)
    return best
worst = None
hi = 6*d - 2
for a, rows in enumerate(ROWS):
    lo = max(4*(d - 1), (a + 2)*d - 2)
    ends = [lo + (hi - lo)*i//32 for i in range(33)]
    for left, right in zip(ends, ends[1:]):
        ok = False
        for row in rows:
            u = tuple(F(c, 100) for c in row)
            assert min(u[1:]) >= 0 and len(u) == 5 + a
            bb = bias(a, right//(d - 1) + 2, u)
            def mean(w):
                ell = F(w - 2*(d - 1), n)
                lim = (0, var, svar, s + F(w - d + 1, n), ell - a*R) + tuple(ell - k*R for k in range(a))
                return bb + sum(x*y for x, y in zip(lim, u))
            for h in range(300, r + 1, 300):
                jump = C(r, h - 2) - C(r - 1, h - 2)
                def surplus(w):
                    return N(r*t, h) - N(r*t - w, h - 2) - n*(C(r, h) - C(r, h - 2) + jump*mean(w))
                mg = min(surplus(left), surplus(right))
                if mg > 0:
                    worst = mg if worst is None else min(worst, mg)
                    ok = True
                    break
            if ok: break
        assert ok, (a, left, right)
print('all 160 middle intervals certified; least surplus', int(worst))
print('secondary Bezout b*floor((rt-1)/(d-1)) =', b*((r*t - 1)//(d - 1)), '< M0 =', M0, b*((r*t - 1)//(d - 1)) < M0)
