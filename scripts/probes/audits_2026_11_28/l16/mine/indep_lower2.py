# Independent recheck of the uniform-order pieces of the 819,801,882 chain:
#  (a) v=1 linear factors, D in [8d-1, P-1] (linear-contact-quotient.md inequality (1),(2));
#  (b) v=2 middle weights, D in [4(d-1), 6d-2] (eighth-list-quadratic-coefficient-contacts.md);
#  (c) residual budgets (normalized-curve formula, linear list count, no-large-factor case);
#  (d) monotone increments of C used by the uniform-order cost bound.
from fractions import Fraction as Fr
import sys as _sys
if len(_sys.argv) > 1:
    _sys.exit("usage: indep_lower2.py")
try:
    with open('/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/l16/mine/indep_lower.py', encoding="utf-8") as _source:
        _base = _source.read().split('# 2. site-adapted')[0]
except OSError as _error:
    _sys.exit(f"usage: indep_lower2.py (requires the indep_lower.py audit scratch file it execs: {_error})")
if not _base.strip():
    _sys.exit("usage: indep_lower2.py (the indep_lower.py audit scratch file is empty)")
exec(_base)

s = Fr(t, n); R = Fr(d, n)

# (d) increments C(r',h') - C(r'-1,h') nondecreasing in r' (needed: J(r'') <= J(r) for r'' <= r)
def inc_ok(r, hp):
    prev = None
    for rr in range(1, r + 1):
        inc = Cc(rr, hp) - Cc(rr - 1, hp)
        if prev is not None and inc < prev:
            return False
        prev = inc
    return True

# (a) linear factors
r = 3000
req(L > b * ((r * t - 1) // (d - 1)), 'linear secondary Bezout')
low, high = 8 * d - 1, P - 1
cuts = {low, high + 1}
for m_ in range(1, high // d + 3):
    for x in (m_ * d - 1, m_ * d):
        if low < x <= high:
            cuts.add(x)
cuts = sorted(cuts)
hs = list(range(150, 3000, 150))
inc_checked = set()
least_lin = None
for left, stop in zip(cuts, cuts[1:]):
    right = stop - 1
    a_ = (left - d + 1) // d; b_ = left // d
    assert a_ == (right - d + 1) // d and b_ == right // d
    def obar(D, j):
        return Fr((j * (j + 1) + 1) * n + a_ * D + b_ * (D - d + 1) - d * a_ * b_, 2 * j * n)
    best = None
    for j in range(2, 40):
        for h in hs:
            J = Cc(r, h - 1) - Cc(r - 1, h - 1)
            base = Cc(r, h) - Cc(r, h - 1)
            sur = min(Nmon(r * t, h) - Nmon(r * t - D, h - 1) - n * (base + J * obar(D, j))
                      for D in (left, right))
            if best is None or sur > best[0]:
                best = (sur, j, h)
    req(best[0] > 0, 'linear piece [%d,%d] best %s' % (left, right, best))
    inc_checked.add(best[2] - 1)
    least_lin = best[0] if least_lin is None else min(least_lin, best[0])
print('linear pieces:', len(cuts) - 1, ' least surplus:', least_lin.__floor__())
for hp in sorted(inc_checked):
    req(inc_ok(3000, hp), 'monotone increments r=3000 h=%d' % hp)
print('monotone increments checked for', len(inc_checked), 'caps at r=3000')

# (c) residual budgets
def curve(B, v):
    return 2 * B * v - v * v + B + d * (4 * B * v - 2 * B - 2 * v * v) + Fr(v * (n - d), t - d)
req(max(7 + 12 * d, Fr(n - d, t - d)) + 3 * L + b <= n, 'linear list budget')
for v in (2, 3):
    req(curve(3, v) + (4 - v) * L + b <= n, 'curve budget v=%d' % v)
print('budgets: linear', max(7 + 12 * d, Fr(n - d, t - d)) + 3 * L + b, ' curve v=2',
      float(curve(3, 2) + 2 * L + b), ' curve v=3', float(curve(3, 3) + L + b), ' n', n)

# (b) middle weights for v = 2
r = 6000
M0 = L - 2 * b * b
req(M0 > b * ((r * t - 1) // (d - 1)), 'middle Bezout')
Var = R - s * s + (s - R) / M0
SVar = R - s * s + (2 * s - R) / M0
ROWS = [
    [(-652,0,5000,0,314)],
    [(-974,0,5000,0,206,427)],
    [(-1057,0,5000,0,80,415,820),(-765,0,3593,0,97,14,699)],
    [(-1231,0,5000,0,107,464,745,0)],
    [(-1213,0,3993,0,174,449,648,0,0)],
]
def phi(j, o):
    i = 0
    while j + i + min(i, 2) < o:
        i += 1
    return i
def bias(a, omax, u):
    m, be, ga, nu, tau = u[:5]; cs = u[5:]
    best = None
    for o in range(omax + 1):
        # F(o,p) = o - [m(p-s) + be (p-s)^2 + ga((p-s)^2 + p^2 [o<=1]/3) + nu p o + tau phi_a(o)
        #              + sum_j c_j p phi_j(o)]  ; maximize over p in [0,1]
        A2 = be + ga + (ga / 3 if o <= 1 else 0)                 # coefficient of p^2 (subtracted)
        A1 = m - 2 * s * (be + ga) + nu * o + sum(c * phi(j, o) for j, c in enumerate(cs))
        A0 = o + m * s - (be + ga) * s * s - tau * phi(a, o)
        def F(p): return A0 - A1 * p - A2 * p * p
        cands = [Fr(0), Fr(1)]
        if A2 > 0:
            pstar = -A1 / (2 * A2)
            if 0 <= pstar <= 1:
                cands.append(pstar)
        val = max(F(p) for p in cands)
        best = val if best is None else max(best, val)
    return best
least_mid = None
hi = 6 * d - 2
for a, rows in enumerate(ROWS):
    lo = max(4 * (d - 1), (a + 2) * d - 2)
    ends = [lo + (hi - lo) * i // 32 for i in range(33)]
    for left, right in zip(ends, ends[1:]):
        done = False
        for row in rows:
            u = [Fr(c, 100) for c in row]
            req(len(u) == 5 + a and all(x >= 0 for x in u[1:]), 'dual row shape a=%d' % a)
            omax = right // (d - 1) + 2
            bi = bias(a, omax, u)
            def Ebound(D):
                E = Fr(D - 2 * (d - 1), n)
                lim = [0, Var, SVar, s + Fr(D - d + 1, n), E - a * R] + [E - j * R for j in range(a)]
                return bi + sum(x * y for x, y in zip(u, lim))
            for h in range(300, r + 1, 300):
                J = Cc(r, h - 2) - Cc(r - 1, h - 2)
                base = Cc(r, h) - Cc(r, h - 2)
                sur = min(Nmon(r * t, h) - Nmon(r * t - D, h - 2) - n * (base + J * Ebound(D))
                          for D in (left, right))
                if sur > 0:
                    least_mid = sur if least_mid is None else min(least_mid, sur)
                    done = True
                    if not inc_ok(r, h - 2):
                        req(False, 'monotone increments r=6000 h=%d' % (h - 2))
                    break
            if done:
                break
        req(done, 'middle piece a=%d [%d,%d]' % (a, left, right))
print('middle least surplus:', least_mid.__floor__() if least_mid is not None else None)
print('ALL OK' if ok else 'SOME CHECK FAILED')
