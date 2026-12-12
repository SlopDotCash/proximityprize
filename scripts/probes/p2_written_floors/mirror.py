#!/usr/bin/env python3
"""Exact integer mirror of the Lean pipeline in
ArkLib/Research/ProximityGap/Frontier/SecondPrimeWrittenFloors.lean.

Every function below mirrors one Lean definition (truncated subtraction, floor division):
* `log_deriv_price`  = LogarithmicComponentCap.logDerivPrice
* `polar_extra`      = PolarNonlinearComponentCap.polarExtraPrice
* `level_price`      = SecondPrimeLevelPrice.levelPrice (no `min` with the lower level)
* `chain_price`      = SecondPrimeLevelPrice.chainPrice (list outermost first)
* `rows`, `cols`, `head_mass` = SecondPrimeResidualAccounting.{rows, cols, headMass}
* `shape_ok`, `cost`, `table_ok` = SecondPrimeWrittenFloors.{Shape.ok, cost, table}
"""
from math import comb

N = 1 << 30
BUDGET = 1 << 31


def sub(a, b):
    return a - b if a >= b else 0


def log_deriv_price(n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    den = sub(t * t, n * d)
    return G + 2 * b * m + ((2 * t * (G + m) * n + n * (2 * C0 + m * n)) // den if den else 0)


def polar_extra(s, a, n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    loss = (G + m) * n
    h = comb(s + 2, 2)
    gap = sub(sub(a * h * t, comb(a + 2, 3) * n), (s * (s + 1) * (s + 2) // 3) * d)
    return G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
        ((h * (a * loss + s * C0)) // gap if gap else 0)


def level_guard(s, a, n, d, t, W, m, b):
    return (0 < s and s * sub(s, 1) < m and a <= s and
            comb(a + 2, 3) * n + (s * (s + 1) * (s + 2) // 3) * d < a * comb(s + 2, 2) * t and
            m * sub(m, 1) <= max(sub((2 * b - 2) * W, b * (b - 1) * d), b))


def chain_price(levels, n, d, t, W, m, b):
    """levels: list outermost first, as in Lean."""
    if not levels:
        return log_deriv_price(n, d, t, W, m, b)
    (s, a), rest = levels[0], levels[1:]
    if W < b * d or m < b:
        return 0
    if level_guard(s, a, n, d, t, W, m, b):
        z = s * sub(s, 1)
        low = chain_price(rest, n, d, t, W, z, b) if b <= z else 0
        return max(polar_extra(s, a, n, d, t, W, m, b), low)
    return chain_price(rest, n, d, t, W, m, b)


def rows(s, r):
    return sum((r - j) * sub(s + 1, j) for j in range(r))


def cols(s, v, d, w):
    return sum(sub(s + 1, j) * sub(w, j * d) for j in range(v + 1))


def head_mass(n, e, d, c, j):
    if j < 3:
        return j * (e + 1)
    den = c + (j - 1) * d
    U = max((j * c * c + den - 1) // den, sub(j * c, comb(j, 2) * d))
    return min(j * (e + 1), sub(j * n, (j - 1) * U))


def weight(k, t, d, p):
    r, b, s, drop = k
    return sub(r * t, p * drop * d)


def shape_ok(k, n, d, t, c, p):
    r, b, s, drop = k
    w = weight(k, t, d, p)
    if not (0 < w and drop * p <= r and r <= s + 1):
        return False
    saving = sub(rows(s, r), rows(s, sub(r, drop)))
    pair = drop * drop * (s + 1)
    for m in range(p + 1):
        if 2 * rows(s, sub(r, drop * m)) + 2 * m * saving + m * pair > 2 * rows(s, r) + m * m * pair:
            return False
    return 2 * n * rows(s, r) + p * sub(p, 1) * d * pair < 2 * cols(s, b, d, w) + 2 * (p * c) * saving


def lin_gap(n, d, t, s2, L):
    return (s2 * sub(L + 1, s2) + 3 * (L + 1) * sub(s2, 1)) * n < (L + 1) * sub(L + 1, s2) * sub(t, d)


def cost(n, d, t, prim, comp, p, L, levels, l, b):
    if b <= 1:
        return L
    W = sub(sub(weight(prim, t, d, p), 1), (l - b) * d)
    return max(L, chain_price(levels, n, d, t, W, comp[2], b))


def table_max(n, d, t, prim, comp, p, L, levels, base, early=None):
    """(maximum label count, argmax) or (None, failing (l, b))."""
    worst, arg = base, None
    if base > BUDGET:
        return None, ('base',)
    for l in range(prim[1] + 1):
        for b in range(1, l + 1):
            cst = cost(n, d, t, prim, comp, p, L, levels, l, b)
            if l * cst > b * (BUDGET - base):
                return None, (l, b)
            val = base + (l * cst + b - 1) // b
            if val > worst:
                worst, arg = val, (l, b)
            if early is not None and worst > early:
                return worst, arg
    return worst, arg


def j_bound(n, d, c):
    """Least J with n < ceil(J c^2 / (c + (J-1) d))."""
    for J in range(1, 1000):
        den = c + (J - 1) * d
        if n < (J * c * c + den - 1) // den:
            return J
    return None


def check_window(rate, e, H, pmax, prims, comps, Ls, levels, verbose=True):
    """Check every hypothesis of the Lean pipeline theorem; return the largest label count."""
    n = N
    d = n // rate - 1
    t = n - e
    c = t - e // H
    assert 0 < H and n + 2 * d < 3 * c and d < t and n * d < t * t
    J = j_bound(n, d, c)
    assert J is not None
    caps = []
    for p in range(pmax + 1):
        js = [j for j in range(J) if min(j, pmax) == p]
        caps.append(max(head_mass(n, e, d, c, j) for j in js) if js else 0)
    overall = 0
    for p in range(pmax + 1):
        prim, comp, L, lv = prims[p], comps[p], Ls[p], levels[p]
        assert shape_ok(prim, n, d, t, c, p), ('prim', p)
        assert shape_ok(comp, n, d, t, c, p), ('comp', p)
        assert H <= L and prim[1] * comp[2] + comp[1] * prim[2] <= L, ('L', p)
        assert 1 <= comp[2] < L + 1 and lin_gap(n, d, t, comp[2], L), ('lingap', p)
        base = caps[p] + prim[2]
        worst, arg = table_max(n, d, t, prim, comp, p, L, lv, base)
        assert worst is not None, ('table', p, arg)
        if verbose:
            print(f'  p={p}: headCap {caps[p]:,} base {base:,} max {worst:,} at {arg} '
                  f'slack {BUDGET - worst:,}')
        overall = max(overall, worst)
    char = max((2 * prims[p][1] - 2) * (weight(prims[p], t, d, p) - 1) for p in range(pmax + 1))
    if verbose:
        print(f'1/{rate} e={e:,}: J={J}, c={c:,}, overall max {overall:,}, slack {BUDGET - overall:,}, '
              f'char bound {char:,}')
    return overall, caps, J, c, char


# ---------------------------------------------------------------------------------------------
# Anchored residual price (SecondPrimeAnchoredPolar.anchoredExtraPrice and
# SecondPrimeAnchoredPipeline.resPrice): triangle (s, a) = (1, 1) with pa = min(p, 2) polynomial
# anchor rows of total lost agreements at most lam = pa * (t - c).

def anchored_extra(s, a, p, lam, n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    loss = (G + m) * n
    h = comb(s + 2, 2)
    gap = sub(a * h * t, comb(a + 2, 3) * n + (s * (s + 1) * (s + 2) // 3) * d + a * lam)
    return G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
        ((sub(h, p) * (a * loss + s * C0)) // gap if gap else 0)


def res_price(levels, pa, lam, n, d, t, W, m, b):
    if W < b * d or m < b:
        return 0
    base = chain_price(levels, n, d, t, W, m, b)
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    if 0 < pa and n + 2 * d + lam < 3 * t and m * sub(m, 1) <= max(A, b):
        return min(base, anchored_extra(1, 1, pa, lam, n, d, t, W, m, b))
    return base


def cost_anchored(n, d, t, c, prim, comp, p, L, levels, l, b):
    if b <= 1:
        return L
    pa = min(p, 2)
    lam = pa * (t - c)
    W = sub(sub(weight(prim, t, d, p), 1), (l - b) * d)
    return max(L, res_price(levels, pa, lam, n, d, t, W, comp[2], b))


def table_max_anchored(n, d, t, c, prim, comp, p, L, levels, base, early=None):
    worst, arg = base, None
    if base > BUDGET:
        return None, ('base',)
    for l in range(prim[1] + 1):
        for b in range(1, l + 1):
            cst = cost_anchored(n, d, t, c, prim, comp, p, L, levels, l, b)
            if l * cst > b * (BUDGET - base):
                return None, (l, b)
            val = base + (l * cst + b - 1) // b
            if val > worst:
                worst, arg = val, (l, b)
            if early is not None and worst > early:
                return worst, arg
    return worst, arg


def check_window_anchored(rate, e, H, pmax, prims, comps, Ls, levels, verbose=True):
    n = N
    d = n // rate - 1
    t = n - e
    c = t - e // H
    assert 0 < H and n + 2 * d < 3 * c and d < t and n * d < t * t
    J = j_bound(n, d, c)
    caps = []
    for p in range(pmax + 1):
        js = [j for j in range(J) if min(j, pmax) == p]
        caps.append(max(head_mass(n, e, d, c, j) for j in js) if js else 0)
    overall = 0
    for p in range(pmax + 1):
        prim, comp, L, lv = prims[p], comps[p], Ls[p], levels[p]
        assert shape_ok(prim, n, d, t, c, p), ('prim', p)
        assert shape_ok(comp, n, d, t, c, p), ('comp', p)
        assert H <= L and prim[1] * comp[2] + comp[1] * prim[2] <= L, ('L', p)
        assert 1 <= comp[2] < L + 1 and lin_gap(n, d, t, comp[2], L), ('lingap', p)
        base = caps[p] + prim[2]
        worst, arg = table_max_anchored(n, d, t, c, prim, comp, p, L, lv, base)
        assert worst is not None, ('table', p, arg)
        if verbose:
            print(f'  p={p}: headCap {caps[p]:,} base {base:,} max {worst:,} at {arg} '
                  f'slack {BUDGET - worst:,}')
        overall = max(overall, worst)
    char = max((2 * prims[p][1] - 2) * (weight(prims[p], t, d, p) - 1) for p in range(pmax + 1))
    if verbose:
        print(f'1/{rate} e={e:,} (anchored): J={J}, c={c:,}, overall max {overall:,}, '
              f'slack {BUDGET - overall:,}, char bound {char:,}')
    return overall, caps, J, c, char
