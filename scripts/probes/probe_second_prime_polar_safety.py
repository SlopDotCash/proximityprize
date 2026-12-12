#!/usr/bin/env python3
"""Integer mirror of ArkLib/Research/ProximityGap/Frontier/SecondPrimePolarSafety.lean.

For each of the four second-prime windows it re-checks every numeric hypothesis of
`polar_badCount_le` (interpolation counts, cutoff, extraction gap, core size, three-core
collinearity, Veronese gap) and the allocation table that Lean checks by `decide +kernel`, and
reports the largest label count and its slack below the budget 2^31. With `--edge` it also
re-runs the small edge scan quoted in docs/research/proximity-gap/second-prime-polar-safety.md.

All arithmetic is natural-number arithmetic with truncated subtraction, as in Lean.
"""
import sys
from math import comb

N = 1 << 30
BUDGET = 1 << 31


def sub(a, b):
    return a - b if a >= b else 0


def log_deriv_price(n, d, t, W, m, b):
    A = sub((2*b - 2)*W, b*(b - 1)*d)
    G = sub((2*b - 2)*m, b*(b - 1))
    C0 = 2*A*G + 2*W*m
    den = sub(t*t, n*d)
    return G + 2*b*m + ((2*t*(G + m)*n + n*(2*C0 + m*n))//den if den else 0)


def polar_component_price(s, a, n, d, t, W, m, b):
    A = sub((2*b - 2)*W, b*(b - 1)*d)
    G = sub((2*b - 2)*m, b*(b - 1))
    C0 = 2*A*G + 2*W*m
    loss = (G + m)*n
    den = sub(t*t, n*d)
    ordinary = (2*t*loss + n*(2*C0 + m*n))//den if den else 0
    h = comb(s + 2, 2)
    gap = sub(sub(a*h*t, comb(a + 2, 3)*n), (s*(s + 1)*(s + 2)//3)*d)
    extra = s*sub(m*sub(m, 1), sub(m, b)*sub(sub(m, b), 1)) + \
        (h*(a*loss + s*C0)//gap if gap else 0)
    return G + 2*b*m + min(ordinary, extra)


def polar_log_deriv_price(s, a, n, d, t, W, m, b):
    z = s*sub(s, 1)
    if s == 0 or m <= z:
        return log_deriv_price(n, d, t, W, m, b)
    low = log_deriv_price(n, d, t, W, z, b) if b <= z else 0
    return max(polar_component_price(s, a, n, d, t, W, m, b), low)


def guard(s, a, n, d, t, W, m, b):
    A = sub((2*b - 2)*W, b*(b - 1)*d)
    veronese = s == 0 or comb(a + 2, 3)*n + (s*(s + 1)*(s + 2)//3)*d < a*comb(s + 2, 2)*t
    return a <= s and veronese and m*sub(m, 1) <= max(A, b)


def guarded_polar_price(s, a, n, d, t, W, m, b):
    if W < b*d or m < b:
        return 0
    if guard(s, a, n, d, t, W, m, b):
        return polar_log_deriv_price(s, a, n, d, t, W, m, b)
    return log_deriv_price(n, d, t, W, m, b)


def polar_head(e, d, c, j):
    if j < 3:
        return j*(e + 1)
    denom = c + (j - 1)*d
    union = (j*c*c + denom - 1)//denom
    return min(j*(e + 1), sub(j*N, (j - 1)*union))


def polar_cost(d, t, L, r1, s2, ps, pa, l, j, b):
    if b <= 1:
        return L
    return max(L, guarded_polar_price(ps, pa, N, d, t, sub(sub(r1*t, 1), (l - b)*d),
                                      sub(s2, j), b))


def jet_rows(s, r):
    return sum((r - j)*sub(s + 1, j) for j in range(r))


def monomials(s, v, d, T):
    return sum(sub(s + 1, j)*sub(T, j*d) for j in range(v + 1))


# rate, errors, primary (r, b, s), companion (r, b, s), polar (s, a); the cutoff and core size
# are the values used in the Lean file.
WINDOWS = (
    (2, 309800000, (23, 32, 85457), (46, 65, 1093), (8, 7), 5589682, 763941769),
    (2, 309812500, (23, 32, 542798), (37, 52, 1170), (9, 8), 28262937, 763929314),
    (4, 529350000, (18, 35, 27103), (34, 68, 896), (7, 5), 2067774, 544391569),
    (4, 529407000, (18, 35, 236515), (30, 60, 935), (8, 6), 14223626, 544334787),
)


def table_maximum(rate, e, prim, comp, polar, L, c):
    """Largest label count of the allocation table, or None if a table row fails."""
    r1, b1, s1 = prim
    s2 = comp[2]
    ps, pa = polar
    d = N//rate - 1
    t = N - e
    worst = 0
    for l in range(b1 + 1):
        for j in range(l + 1):
            base = s1 + polar_head(e, d, c, j)
            if base > BUDGET:
                return None
            worst = max(worst, base)
            for b in range(1, l - j + 1):
                cost = polar_cost(d, t, L, r1, s2, ps, pa, l, j, b)
                if (l - j)*cost > b*(BUDGET - base):
                    return None
                worst = max(worst, base + ((l - j)*cost + b - 1)//b)
    return worst


def hypotheses(rate, e, prim, comp, polar, L, c):
    """The numeric hypotheses of `polar_badCount_le`, by name."""
    (r1, b1, s1), (r2, b2, s2), (ps, pa) = prim, comp, polar
    d = N//rate - 1
    t = N - e
    return {
        'hte, ht0': t + e == N and t > 0,
        'hr, hs': 0 < r1 <= s1 + 1 and 0 < r2 <= s2 + 1,
        'hcnt1': N*jet_rows(s1, r1) < monomials(s1, b1, d, r1*t),
        'hcnt2': N*jet_rows(s2, r2) < monomials(s2, b2, d, r2*t),
        'hL, hL0': b1*s2 + b2*s1 <= L and L > 0,
        'hdt, hJ': d < t and N*d < t*t,
        'hs2, hs2L': 1 <= s2 < L + 1,
        'hLinGap': (s2*(L + 1 - s2) + 3*(L + 1)*(s2 - 1))*N < (L + 1)*(L + 1 - s2)*(t - d),
        'hc': c <= t - e//L,
        'hover': N + 2*d < 3*c,
        'veronese gap': comb(pa + 2, 3)*N + (ps*(ps + 1)*(ps + 2)//3)*d < pa*comb(ps + 2, 2)*t,
    }


def verify():
    ok = True
    for (rate, e, prim, comp, polar, L, c) in WINDOWS:
        checks = hypotheses(rate, e, prim, comp, polar, L, c)
        failed = [name for name, value in checks.items() if not value]
        worst = table_maximum(rate, e, prim, comp, polar, L, c)
        t = N - e
        char = (2*prim[1] - 2)*(prim[0]*t - 1)
        status = 'ok' if not failed and worst is not None else f'FAIL {failed}'
        print(f'1/{rate} e={e:,} shapes {prim} {comp} polar {polar}: {status}; '
              f'largest count {worst:,} (slack {BUDGET - worst:,}); characteristic > {char:,}')
        ok &= not failed and worst is not None
    return ok


def least_total_degree(r, b, d, t):
    """Least s with a positive interpolation count for the shape (r, b, s), if any below 2^23."""
    lo, hi = max(r - 1, b), 1 << 23
    if N*jet_rows(hi, r) >= monomials(hi, b, d, r*t):
        return None
    while lo < hi:
        mid = (lo + hi)//2
        if N*jet_rows(mid, r) < monomials(mid, b, d, r*t):
            hi = mid
        else:
            lo = mid + 1
    return lo


def best_window(rate, e, r1, b1, companions, polars):
    """Smallest table maximum over the given companions and polar pairs (None: no table)."""
    d = N//rate - 1
    t = N - e
    s1 = least_total_degree(r1, b1, d, t)
    if s1 is None:
        return None
    best = None
    for (r2, b2) in companions:
        s2 = least_total_degree(r2, b2, d, t)
        if s2 is None:
            continue
        L = max(s1*b2 + b1*s2 + 1, e//256 + 1)
        c = t - e//L
        for polar in polars:
            if not all(hypotheses(rate, e, (r1, b1, s1), (r2, b2, s2), polar, L, c).values()):
                continue
            w = table_maximum(rate, e, (r1, b1, s1), (r2, b2, s2), polar, L, c)
            if w is not None and (best is None or w < best[0]):
                best = (w, (r1, b1, s1), (r2, b2, s2), polar)
    return best


def edge():
    half_companions = [(r, b) for r in range(33, 48) for b in range(46, 67)]
    quarter_companions = [(r, b) for r in range(26, 36) for b in range(52, 71)]
    cases = (
        (2, 309812500, 23, 32, half_companions, [(8, 7), (9, 8)]),
        (2, 309812600, 23, 32, half_companions, [(8, 7), (9, 8)]),
        (4, 529407000, 18, 35, quarter_companions, [(8, 6), (7, 5)]),
        (4, 529407100, 18, 35, quarter_companions, [(8, 6), (7, 5)]),
    )
    for (rate, e, r1, b1, comps, polars) in cases:
        best = best_window(rate, e, r1, b1, comps, polars)
        verdict = 'no feasible table' if best is None else f'feasible, {best}'
        print(f'1/{rate} e={e:,} primary ({r1}, {b1}): {verdict}')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--edge']):
        raise SystemExit(
            'usage: probe_second_prime_polar_safety.py [--edge]')
    good = verify()
    if '--edge' in sys.argv:
        edge()
    print('ALL WINDOWS OK' if good else 'SOME WINDOW FAILED')
    sys.exit(0 if good else 1)
