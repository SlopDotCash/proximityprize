# Independent re-implementation (exact integers/rationals) of the finite checks behind
# sixteenth-list-factor-contact-orders.md (claimed safety through 819,801,882 errors, list <= n).
# Written from the notes, not from the repository verifier.
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(
        description="Independent exact check of the sixteenth-list factor contact orders (n=2^30, k=n/16)."
    , allow_abbrev=False).parse_args()
from fractions import Fraction as Fr
from math import comb
import sys

n = 2**30
k = n // 16
d = k - 1
t = -((-473 * n) // 2000)          # ceil(473 n / 2000)
P = 9 * t
b = (P - 1) // (d - 1)
L = n // 13
print('t =', t, ' n-t =', n - t, ' P =', P, ' b =', b, ' L =', L)

def C(r, h):
    """Local contact rank: sum over blocks (bb, a) of min(#K, r-bb)."""
    if r <= 0 or h < 0:
        return 0
    tot = 0
    for bb in range(r):
        rows = r - bb
        # a ranges over j+k with 0<=j<=bb, 0<=k<=h ; #K(bb,a) = #{j : max(0,a-h)<=j<=min(a,bb)}
        # sum_a min(#K, rows). #K as function of a: increases 1..min(bb,h)+1, plateau, decreases.
        m = min(bb, h) + 1     # plateau height
        M = max(bb, h) + 1     # number of a with full plateau region boundaries
        # a from 0..bb+h : #K(a) = min(a, bb, h, bb+h-a) + 1
        # count via formula: sum_{a=0}^{bb+h} min(min(a, bb+h-a, bb, h)+1, rows)
        # closed form: values 1..m-1 twice (ramps), m for (bb+h+1) - 2(m-1) values
        # 2 * sum_{v=1}^{m-1} min(v, rows), in O(1)
        if rows >= m - 1:
            ramp = (m - 1) * m // 2
        else:
            ramp = rows * (rows + 1) // 2 + (m - 1 - rows) * rows
        s = 2 * ramp + (bb + h + 1 - 2 * (m - 1)) * min(m, rows)
        tot += s
    return tot

# cache C for speed on repeated queries
_cache = {}
def Cc(r, h):
    key = (r, h)
    if key not in _cache:
        _cache[key] = C(r, h)
    return _cache[key]

def Nmon(w, h):
    """# monomials X^i Y^j V^k, weight i + j d + k (d-1) < w, k <= h."""
    tot = 0
    for kk in range(h + 1):
        z = w - kk * (d - 1)
        if z <= 0:
            break
        q = (z - 1) // d          # j = 0..q have z - j d >= 1
        tot += (q + 1) * z - d * q * (q + 1) // 2
    return tot

ok = True
def req(cond, msg):
    global ok
    if not cond:
        ok = False
        print('FAIL:', msg)

# 1. primary interpolation
prim = Nmon(P, 4) - n * Cc(9, 4)
print('primary surplus N(9t,4) - n C(9,4) =', prim, ' C(9,4)=', Cc(9, 4))
req(prim > 0, 'primary')
req(4 * L + b <= n, 'no large factor')

# 2. site-adapted secondary (v = 2, 3, 4), boards copied from the note's verifier only as
#    candidate parameters; every inequality is recomputed here.
BOARDS = {
    2: [(795,300),(825,307),(810,303),(870,262),(945,270),(1125,284),
        (1410,247),(1710,217),(1935,191),(2055,169),(2145,151),(2280,125)],
    3: [(810,269),(825,240),(945,199),(1335,191),(1920,160),(2190,121)],
    4: [(870,227),(885,188),(930,174),(1005,162),(1665,148),(2040,116)],
}
r = 3000
omax = (P - 1) // d + 4   # generous: use v=4 bound for all, i.e. larger range -> more conservative

def S(w, h):
    tot = Fr(0)
    for kk in range(h + 1):
        z = w - kk * (d - 1)
        tot += Fr(z * z + d * z, 2 * d)
    return tot

def site_cost(h, lam, v, omax_v):
    worst = 0
    for o in range(omax_v + 1):
        q = max(0, r - lam * o)
        worst = max(worst, Cc(q, h) - Cc(q - o, h - v))
    return n * worst

def wcut(D, a, lam):
    return (r - a) * t - lam * (t + D - d + 1)

results = {}
exact_checks = 0
for v in (2, 3, 4):
    lo = 6 * d - 2 if v == 2 else 4 * (d - 1)
    hi = P - 1
    omax_v = hi // d + v
    costs = {(h, lam): site_cost(h, lam, v, omax_v) for h, lam in BOARDS[v]}
    cuts = [lo + (hi - lo) * i // 256 for i in range(257)]
    least = None
    for left, right in zip(cuts, cuts[1:]):
        found = False
        for h, lam in BOARDS[v]:
            if v * lam * lam - (h - v + 1) * (2 * lam + 1) > 0:
                continue
            for a in (1, 2, 3, 4):
                wl, wr = wcut(left, a, lam), wcut(right, a, lam)
                if wr - right < h * (d - 1):
                    continue
                elig_num = (L - b * b) * a * t        # eligible >= elig_num / (r t - w)
                res_deg = v * ((wl - 1) // d) + h * b
                if not elig_num > (r * t - wr) * res_deg:
                    continue
                cost = costs[(h, lam)]
                m = min(S(wcut(D, a, lam), h) - S(wcut(D, a, lam) - D, h - v)
                        - Fr((h - v + 1) * d, 8) - cost for D in (left, right))
                if m > 0:
                    # sanity: exact monomial counts at both endpoints and the midpoint
                    for D in (left, (left + right) // 2, right):
                        w = wcut(D, a, lam)
                        ex = Nmon(w, h) - Nmon(w - D, h - v) - cost
                        if ex <= 0:
                            print('exact count fails at', v, D, h, lam, a, ex)
                            ok = False
                        exact_checks += 1
                    least = m if least is None else min(least, m)
                    found = True
                    break
            if found:
                break
        req(found, 'site-adapted board v=%d [%d,%d]' % (v, left, right))
    results[v] = least.__floor__() if least is not None else None
print('site-adapted least smooth surpluses:', results, ' exact spot checks:', exact_checks)
