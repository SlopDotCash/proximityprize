"""Conjecture DHCL in closed form: e*(n,k,B) = min over head families of explicit expressions.
Each family value is an UPPER bound for e* given a construction (proved constructions for
H1,H2,H3(ceil(2N/3)),P3,P4,T3,S4,Q4,T31,L6 at their admissible ratios); the conjecture is that
the minimum is exact.  Returns (e or None for 'all radii safe', list of attaining families).
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: dhcl.py")

from math import comb, isqrt

def cdiv(a, b):
    return -((-a) // b)

def big_binom_exceeds(n, r, bound):
    """C(n,r) > bound ?  (cheap for huge n)"""
    if r < 0 or r > n:
        return False
    if n <= 4096:
        return comb(n, r) > bound
    # crude but safe: C(n,r) >= (n/r)^r ; for our ranges this is astronomically large
    r = min(r, n - r)
    val = 1
    for i in range(r):
        val = val * (n - i) // (i + 1)
        if val > bound:
            return True
    return val > bound

def families(n, k, B, tau3='saturated'):
    N = n - k
    h = n // 4
    c = {2: 1, 4: 2, 8: 3, 16: 4}.get(n // k) if n % k == 0 else None
    F = {}
    # ---- capacity regime
    if not big_binom_exceeds(n, k + 1, B):
        return {'C': None}          # C(n,k+1) <= B : every radius safe (q >= C(n,k+1)^2 regime)
    F['C1'] = n - k - 1
    if n <= 4096 and B < cdiv(comb(n, k + 2), n):
        F['C2'] = n - k - 2         # prescribed-product list at t = k+2
    # ---- one head
    if B <= n - k - 1:
        F['H1'] = B
    if c == 1 and n >= 64 and B in (h, h + 1):
        F['H1a'] = h - 1            # M(h-1) = h+2 at rate 1/2
    if k >= 2:
        F['H2'] = max(cdiv(N, 2), B // 2)
        t3 = cdiv(2 * N, 3) if tau3 == 'proved' else n - 1 - (n + 2 * k - 2) // 3
        F['H3'] = max(t3, B // 3)
    if c == 1 and n >= 16:
        F['P3'] = max(h + 1, B // 3)   # three collinear power-pencil heads: cap 3(e+1) for e >= h+1 (LP-verified)
    if n >= 1024 and c is not None:
        tri = n - 1 - (n + 2 * k - 2) // 3       # any noncollinear triple needs e >= tri
        if c >= 2:
            m = 3 * k // 4                       # cubic pencil pulled back to degree 3k/4
            S = 3 * m
            elo = n - 1 - (n + 2 * k + m - 4) // 3
            F['T3'] = max(B // 3, (B + 3 * n - 3 * k - S) // 6 + 1, elo)
            beta = 3 * k // 4
            F['Q4'] = max(B // 4, n - 1 - (n + 3 * (k - 2) + beta) // 4, tri)
            if c >= 3:
                Tm = (n + 3 * k - 4 + beta) // 4
                e31 = n - 1 - Tm
                # label count of 3+1 at its threshold; raise e until labels exceed B
                while 3 * n - 2 + 2 * beta - 3 * (n - e31 - 1) <= B:
                    e31 += 1
                F['T31'] = max(e31, tri)
            # cyclic cubics at ratio 3/16 (c=2) etc.
            Ms = 8 * 2 ** (c - 1)
            ben = 3 * (n // Ms)
            F['L6'] = max(B // 6, n - 1 - (n + 5 * (k - 2) + ben) // 6, tri)
        else:
            F['S4'] = max(B // 4, (B + 3 * n // 4 - 2) // 6 + 1)
            F['L6'] = max(B // 6, n - 1 - (n + 5 * (k - 2) + 3 * n // 8) // 6, tri)
    return F

def dhcl(n, k, B, tau3='saturated'):
    F = families(n, k, B, tau3)
    vals = {f: v for f, v in F.items() if v is not None}
    if not vals:
        return None, ['safe'], F
    e = min(vals.values())
    return e, sorted(f for f, v in vals.items() if v == e), F

if __name__ == '__main__':
    n = 2 ** 30
    for c, B, name in [(2, n, 'P1 1/2'), (4, n, 'P1 1/4'), (8, n, 'P1 1/8'), (16, n, 'P1 1/16'),
                       (2, 2 * n, 'P2 1/2'), (4, 2 * n, 'P2 1/4'), (8, 2 * n, 'P2 1/8'), (16, 2 * n, 'P2 1/16')]:
        e, w, F = dhcl(n, n // c, B)
        print(f'{name:8s} e*={e}  via {w}   ', {f: v for f, v in F.items()})


# ---------------------------------------------------------------------------
# LP-backed evaluation: closed forms are used as cheap lower bounds for each LP family's
# threshold; the exact LP (conjecture.py) is consulted only when the family could attain
# the minimum.  Floors (feasibility thresholds) are computed once by LP at B = 0.
_LPF = ('T3', 'S4', 'Q4', 'T31', 'L6')
_floor_cache = {}

def _lp_value(name, n, k, B):
    from conjecture import lp_family_threshold, T31_threshold
    if name == 'T31':
        return T31_threshold(n, k, B)
    return lp_family_threshold(name, n, k, B, extra_dilations=0)

def _floor(name, n, k):
    key = (name, n, k)
    if key not in _floor_cache:
        _floor_cache[key] = _lp_value(name, n, k, 0)
    return _floor_cache[key]

def dhcl_lp(n, k, B, tau3='saturated'):
    F = families(n, k, B, tau3)
    closed = {f: v for f, v in F.items() if v is not None and f not in _LPF}
    if 'C' in F and F['C'] is None:
        return None, ['safe'], F
    best = min(closed.values()) if closed else None
    out = dict(closed)
    for name in _LPF:
        if name not in F or F[name] is None:
            continue
        fl = _floor(name, n, k)
        if fl is None:
            continue
        lb = max(F[name], fl) if name in ('T3', 'S4') else F[name]
        if best is not None and lb >= best:
            out[name] = ('>=', lb)
            continue
        v = _lp_value(name, n, k, B)
        out[name] = v
        if v is not None and (best is None or v < best):
            best = v
    which = sorted(f for f, v in out.items() if v == best)
    return best, which, out


# ---------------------------------------------------------------------------
# Generic Lagrange-design tail (planar heads through (D+1)-subsets of V vertex fibres of
# mu_M, no three blocks in a (D+2)-face):  j <= 2 C(V,D+1)/(D+2).
# Each head has forced core c0 = (D+1) s + R (vertex fibres + locator), s = n/M,
# R = k-2-D s; feasibility of cores T: j T <= n + s (j(D+1) - V) + (j-1) R;
# labels = j (n - max(T, c0)).  E_gen = least e over designs with labels > B.
from math import comb as _comb

def E_gen(n, k, B, Ms=(8, 16, 32, 64, 128)):
    best = None
    arg = None
    tri = n - 1 - (n + 2 * k - 2) // 3
    for M in Ms:
        if M > n:
            continue
        s = n // M
        for D in range(1, M):
            R = k - 2 - D * s
            if R < 0:
                break
            for V in range(D + 3, M):
                Jmax = 2 * _comb(V, D + 1) // (D + 2)
                c0 = (D + 1) * s + R
                # candidate j values: geometric grid plus neighbourhood of B/(n/2)
                cand = set()
                j = 3
                while j <= min(Jmax, 10 ** 12):
                    cand.add(j); j = max(j + 1, int(j * 1.05))
                cand.add(min(Jmax, 10 ** 12))
                for jj in list(cand):
                    for d in (-2, -1, 1, 2):
                        if 3 <= jj + d <= Jmax:
                            cand.add(jj + d)
                for j in cand:
                    Tmax = (n + s * (j * (D + 1) - V) + (j - 1) * R) // j
                    # need labels j*(n - max(T,c0)) > B
                    if j * (n - c0) <= B:
                        continue
                    Tlab = n - B // j - 1          # T <= Tlab  <=>  j (n-T) > B
                    T = min(Tmax, Tlab)
                    if T < 0:
                        continue
                    e = max(n - 1 - T, tri)
                    if best is None or e < best:
                        best, arg = e, (M, D, V, j)
    return best, arg


_design_cache = {}
def _designs(n, k, jcap):
    key = (n, k, jcap)
    if key in _design_cache:
        return _design_cache[key]
    out = []
    for M in (8, 16, 32, 64, 128):
        if M > n:
            continue
        s = n // M
        for D in range(1, M):
            R = k - 2 - D * s
            if R < 0:
                break
            for V in range(D + 3, M):
                Jmax = min(2 * _comb(V, D + 1) // (D + 2), jcap)
                c0 = (D + 1) * s + R
                for j in range(3, Jmax + 1):
                    Tmax = (n + s * (j * (D + 1) - V) + (j - 1) * R) // j
                    out.append((j, Tmax, c0))
    # keep, for each j, the design with the largest Tmax (ties: smaller c0)
    best = {}
    for j, Tmax, c0 in out:
        if j not in best or (Tmax, -c0) > (best[j][0], -best[j][1]):
            best[j] = (Tmax, c0)
    _design_cache[key] = best
    return best

def E_gen_fast(n, k, B, jcap=64):
    tri = n - 1 - (n + 2 * k - 2) // 3
    best = None
    for j, (Tmax, c0) in _designs(n, k, jcap).items():
        if j * (n - c0) <= B:
            continue
        T = min(Tmax, n - B // j - 1)
        e = max(n - 1 - T, tri)
        if best is None or e < best:
            best = e
    return best

_old_dhcl_lp = dhcl_lp
def dhcl_lp(n, k, B, tau3='saturated'):
    e, which, out = _old_dhcl_lp(n, k, B, tau3)
    if n >= 1024 and e is not None and k * 2 <= n:
        g = E_gen_fast(n, k, B, jcap=64 if B <= 4 * n else 4096)
        out['G'] = g
        if g is not None and g < e:
            return g, ['G'], out
        if g == e:
            which = sorted(set(which) | {'G'})
    return e, which, out
