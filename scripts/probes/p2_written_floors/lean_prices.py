#!/usr/bin/env python3
"""Exact natural-number mirrors of the kernel-checked nonlinear component prices.

Every function mirrors a Lean definition with truncated subtraction and floor division:
* `log_deriv_price`        = TwoSurfaceFactorAccounting.logDerivPrice
* `polar_component_price`  = PolarNonlinearComponentCap.polarComponentPrice
* `polar_log_deriv_price`  = PolarNonlinearComponentCap.polarLogDerivPrice
* `guarded_polar_price`    = SecondPrimePolarSafety.guardedPolarPrice
"""
from math import comb


def sub(a, b):
    return a - b if a >= b else 0


def log_deriv_price(n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    den = sub(t * t, n * d)
    return G + 2 * b * m + ((2 * t * (G + m) * n + n * (2 * C0 + m * n)) // den if den else 0)


def polar_component_price(s, a, n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    loss = (G + m) * n
    den = sub(t * t, n * d)
    ordinary = (2 * t * loss + n * (2 * C0 + m * n)) // den if den else 0
    h = comb(s + 2, 2)
    gap = sub(sub(a * h * t, comb(a + 2, 3) * n), (s * (s + 1) * (s + 2) // 3) * d)
    extra = s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
        (h * (a * loss + s * C0) // gap if gap else 0)
    return G + 2 * b * m + min(ordinary, extra)


def polar_log_deriv_price(s, a, n, d, t, W, m, b):
    z = s * sub(s, 1)
    if s == 0 or m <= z:
        return log_deriv_price(n, d, t, W, m, b)
    low = log_deriv_price(n, d, t, W, z, b) if b <= z else 0
    return max(polar_component_price(s, a, n, d, t, W, m, b), low)


def guard(s, a, n, d, t, W, m, b):
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    veronese = s == 0 or comb(a + 2, 3) * n + (s * (s + 1) * (s + 2) // 3) * d < a * comb(s + 2, 2) * t
    return a <= s and veronese and m * sub(m, 1) <= max(A, b)


def guarded_polar_price(s, a, n, d, t, W, m, b):
    if W < b * d or m < b:
        return 0
    if guard(s, a, n, d, t, W, m, b):
        return polar_log_deriv_price(s, a, n, d, t, W, m, b)
    return log_deriv_price(n, d, t, W, m, b)


def min_guarded_price(pairs, n, d, t, W, m, b):
    """Minimum of the guarded prices over a list of polar pairs (each is a valid cap)."""
    return min(guarded_polar_price(s, a, n, d, t, W, m, b) for (s, a) in pairs)


def polar_extra_price(s, a, n, d, t, W, m, b):
    """PolarNonlinearComponentCap.polarExtraPrice (high-range Veronese polar cap)."""
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    loss = (G + m) * n
    h = comb(s + 2, 2)
    gap = sub(sub(a * h * t, comb(a + 2, 3) * n), (s * (s + 1) * (s + 2) // 3) * d)
    return G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
        (h * (a * loss + s * C0) // gap if gap else 0)


def level_price(low, s, a, n, d, t, W, m, b):
    """Proposed combinator: low-range cap `low` (a function of (n,d,t,W,m,b)) below actual total
    degree z = s(s-1), Veronese polar (s, a) above it.  Returns 0 on the vacuous range."""
    if W < b * d or m < b:
        return 0
    z = s * sub(s, 1)
    if s > 0 and z < m and guard(s, a, n, d, t, W, m, b):
        lowz = low(n, d, t, W, z, b) if b <= z else 0
        return max(min(low(n, d, t, W, m, b), polar_extra_price(s, a, n, d, t, W, m, b)), lowz)
    return low(n, d, t, W, m, b)


def chain_price(levels):
    """Iterated level price: levels = [(s1,a1), (s2,a2), ...] from the bottom up, starting from
    the logarithmic price."""
    def base(n, d, t, W, m, b):
        return log_deriv_price(n, d, t, W, m, b)
    f = base
    for (s, a) in levels:
        f = (lambda g, s, a: (lambda n, d, t, W, m, b: level_price(g, s, a, n, d, t, W, m, b)))(f, s, a)
    return f


def anchored_extra_price(s, a, p, lossfix, n, d, t, W, m, b):
    """Mirror of VeroneseCheapRowPolarCap.veronese_polar_cap with p fixed polynomial rows
    (denominator one, total lost agreements `lossfix`), plus the discarded allowance G + 2bm.
    Returns None when the determinant gap is not positive or p > s + 1."""
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    G = sub((2 * b - 2) * m, b * (b - 1))
    C0 = 2 * A * G + 2 * W * m
    loss = (G + m) * n
    h = comb(s + 2, 2)
    if p > s + 1 or p >= h:
        return None
    lhs = comb(a + 2, 3) * n + (s * (s + 1) * (s + 2) // 3) * d + a * lossfix
    rhs = a * h * t
    if lhs >= rhs:
        return None
    gap = rhs - lhs
    return G + 2 * b * m + s * sub(m * sub(m, 1), sub(m, b) * sub(sub(m, b), 1)) + \
        ((h - p) * (a * loss + s * C0)) // gap


def anchored_level_price(low, s, a, p, lossfix, n, d, t, W, m, b):
    """Level combinator with p anchors at the (s, a) level."""
    if W < b * d or m < b:
        return 0
    z = s * sub(s, 1)
    A = sub((2 * b - 2) * W, b * (b - 1) * d)
    if s > 0 and z < m and a <= s and m * sub(m, 1) <= max(A, b):
        ex = anchored_extra_price(s, a, p, lossfix, n, d, t, W, m, b)
        if ex is not None:
            lowz = low(n, d, t, W, z, b) if b <= z else 0
            return max(min(low(n, d, t, W, m, b), ex), lowz)
    return low(n, d, t, W, m, b)
