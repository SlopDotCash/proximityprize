#!/usr/bin/env python3
"""Retained cascade: exact eighth-rate MCA certificate.

Standard library only. No input data, network, assertions, floating point or
imports from other probes in the original three profiles. The joint,
offcore, weighted and dual profiles check the exact rational tables in eighth_contact_sections. Lattice engine adapted from in-tree brion_bands.py
and probe_mca_capped_rank.py; combined-cap ranks from
probe_mca_quarter_mixed.py. New pricing and full accounting below.
Default certificate is specified in main below.
The program verifies arithmetic, not the written algebraic geometry.
"""

from fractions import Fraction
from functools import cache
from itertools import product, pairwise
from math import comb, gcd, ceil
import argparse

F = Fraction
DIM = 6
IDENTITY = tuple(tuple(int(i == j) for j in range(DIM)) for i in range(DIM))
n = 2**30
k = n // 8
D = k - 1
A = 321974000
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128
UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@cache
def inverse(rows):
    a = [list(x + y) for x, y in zip(rows, IDENTITY)]
    prev = 1
    for k in range(DIM):
        h = next((i for i in range(k, DIM) if a[i][k]))
        a[k], a[h] = (a[h], a[k])
        row = a[k]
        p = row[k]
        for i in range(DIM):
            if k != i:
                q = a[i][k]
                a[i] = [(p * x - q * y) // prev for x, y in zip(a[i], row)]
        prev = p
    sign = 1 if prev > 0 else -1
    D = abs(prev)
    B = tuple((tuple((sign * x for x in row[DIM:])) for row in a))
    if not (
        D
        and all(
            (
                dot(row, col) == D * (i == j)
                for i, row in enumerate(rows)
                for j, col in enumerate(zip(*B))
            )
        )
    ):
        raise ArithmeticError(
            "Exact check failed: D and all((dot(row, col) == D * (i == j) for i, row in enumerate(rows) for j, col in enumerate(zip(*B))))"
        )
    return (D, B)


def shift(f, p):
    a, b, c, d, e, h, k = f
    return (
        a,
        b + p * a,
        c + p * (2 * b + p * a),
        d + p * (3 * c + p * (3 * b + p * a)),
        e + p * (4 * d + p * (6 * c + p * (4 * b + p * a))),
        h + p * (5 * e + p * (10 * d + p * (10 * c + p * (5 * b + p * a)))),
        k
        + p
        * (6 * h + p * (15 * e + p * (20 * d + p * (15 * c + p * (6 * b + p * a))))),
    )


def mul(f, g):
    return tuple(
        (
            sum((comb(i, j) * f[j] * g[i - j] for j in range(i + 1)))
            for i in range(DIM + 1)
        )
    )


def shiftadd(out, src, col, p, h, D):
    delta = tuple((h * t for t in col))
    for u, f in src.items():
        v = tuple(((x + y) % D for x, y in zip(u, delta)))
        g = shift(f, p * h)
        if v in out:
            g = tuple(map(int.__add__, out[v], g))
        out[v] = g


def geometric(src, col, p, d, D):
    """Multiply by the first d terms of a geometric series in the residue group."""
    if d == 1:
        return src
    half = geometric(src, col, p, d // 2, D)
    dest = half.copy()
    shiftadd(dest, half, col, p, d // 2, D)
    if d % 2:
        shiftadd(dest, src, col, p, d - 1, D)
    return dest


@cache
def table(R, k):
    """Numerators by residue, with the regular factors of the denominators absorbed."""
    D, B = inverse(R)
    vals = tuple((dot(col, tuple((k**i for i in range(DIM)))) for col in zip(*B)))
    if not all(vals):
        raise ValueError("The specialization is orthogonal to a cone ray")
    terms = {(0,) * DIM: (1, 0, 0, 0, 0, 0, 0)}
    td = (1, 0, 0, 0, 0, 0, 0)
    den = 720
    for col, p in zip(zip(*B), vals):
        d = D // gcd(D, *col)
        terms = geometric(terms, col, -p, d, D)
        q = d * p
        td = mul(td, (210, 105 * q, 35 * q * q, 0, -7 * q**4, 0, 5 * q**6))
        den *= 210 * q
    if not len(terms) == D:
        raise ArithmeticError("Exact check failed: len(terms) == D")
    return (vals, {u: mul(f, td) for u, f in terms.items()}, den)


@cache
def cone(R, k):
    D, B = inverse(R)
    vals, terms, den = table(R, k)
    return (D, B, vals, terms, den)


@cache
def edge(A, v, h):
    D, B = inverse(tuple((A[i] for i in v)))
    coeff = tuple((dot(A[h], col) for col in zip(*B)))
    return (D, coeff, next((x for x in coeff if x), -1) < 0)


def clip(A, b, vs, h):

    def inside(v):
        D, c, s = edge(A, v, h)
        slack = D * b[h] - sum((b[i] * x for i, x in zip(v, c)))
        return s if slack == 0 else slack > 0

    keep = {v for v in vs if inside(v)}
    if len(keep) == len(vs) or not keep:
        return keep

    def ridges(s):
        return {v[:j] + v[j + 1 :] for v in s for j in range(6)}

    return keep | {v + (h,) for v in ridges(keep) & ridges(vs - keep)}


def brion(bounds, base, sub, k=101):
    cons = []
    for e, (lo, hi) in zip(IDENTITY, bounds):
        cons.extend([(tuple((-a for a in e)), -lo), (e, hi)])
    sep = len(cons) + len(base)
    A, b = zip(*cons + base + sub)
    vs = set(product(*(range(i, i + 2) for i in range(0, 12, 2))))
    for h in range(12, sep):
        vs = clip(A, b, vs, h)
    full = vs
    if sub:
        for h in range(sep, len(A)):
            vs = clip(A, b, vs, h)
    else:
        vs = set()
    ans = Fraction()
    for v in full ^ vs:
        D, B, vals, terms, den = cone(tuple((A[i] for i in v)), k)
        b0 = tuple((b[i] for i in v))
        u = tuple((dot(row, b0) % D for row in B))
        ans += Fraction(
            (1 if v in full else -1) * shift(terms[u], dot(vals, b0))[6], den
        )
    if not (ans.denominator == 1 and ans >= 0):
        raise ArithmeticError("Exact check failed: ans.denominator == 1 and ans >= 0")
    return int(ans)


@cache
def plainrank(m, W, L, H, V=None, k=101):
    if m <= 0:
        return 0
    bounds = [(0, W), (0, W), (0, L), (0, m - 1), (1, m), (0, H)]
    base = [((1, 2, 3, 0, 0, 0), W), ((1, 1, 1, 1, 0, 1), H), ((0, 0, 0, 1, 1, 0), m)]
    if V is not None:
        base.append(((1, 1, 1, 1, 0, 0), V))
    sub = [
        ((0, 0, 0, -3, 1, 0), 0),
        ((0, 0, 1, -2, 1, 0), L),
        ((3, 6, 9, 0, 1, 0), 3 * W),
        ((2, 4, 7, 0, 1, 0), 2 * W + L),
        ((0, 1, 3, 0, 1, 0), W),
        ((0, 2, 4, 0, 1, 0), W + L),
        ((3, 12, 18, 0, 4, 0), 6 * W),
        ((2, 8, 13, 0, 3, 0), 4 * W + L),
    ]
    return brion(bounds, base, sub, k)


@cache
def local(m, W, L, V, H, U, K, M):
    if m <= 0:
        return 0

    def one(bit):
        if L < bit:
            return 0
        bounds = [(0, W), (0, W), (0, (L - bit) // 2), (0, m - 1), (1, m), (0, H)]
        base = [
            ((1, 2, 6, 0, 0, 0), W - 3 * bit),
            ((1, 1, 2, 1, 0, 1), H - bit),
            ((0, 0, 0, 1, 1, 0), m),
            ((0, 1, 4, 0, 0, 0), U - 2 * bit),
            ((0, 1, 2, 0, 0, 0), K - bit),
            ((0, 2, 6, 0, 0, 0), M - 3 * bit),
        ]
        if V is not None:
            base.append(((1, 1, 2, 1, 0, 0), V - bit))
        s = (0, 0, 0, 0, 1)
        e = (W - 3 * bit, -1, -2, -6, 0)
        f = (L - bit, 0, 0, -2, 0)
        i = (0, 1, 0, 0, 0)
        j = (0, 0, 1, 0, 0)
        a = (U - 2 * bit, 0, -1, -4, 0)
        b = (K - bit, 0, -1, -2, 0)
        c = (M - 3 * bit, 0, -2, -6, 0)
        d = ((M - 3 * bit) // 2, 0, -1, -3, 0)
        sub = []

        def add(t, *expr):
            q0, *coeff = map(sum, zip(*expr))
            sub.append((tuple((-d for d in coeff)) + (t, 0), q0))

        add(1, e, i, j)
        for p in [s, e]:
            add(1, p, p, p)
            add(1, p, p, f)
            if p != s:
                add(4, *[p] * 6 + [i] * 3)
                add(3, p, p, p, p, i, i, f)
                add(1, p, i, f)

            def upper(r, *rest, p=p):
                add(r, *[p] * r, *rest)
                if p != s:
                    add(2 * r, *[e, e, i] * r, *rest)

            for x, y in [(a, a), (a, f), (j, a), (b, b), (b, f), (d, d), (d, f)]:
                upper(1, x, y)
            upper(3, c, c, j, j)
            upper(2, c, j, f)
        return brion(bounds, base, sub)

    return one(0) + one(1)


@cache
def sizes(W, L, V, H, U, K, M):

    def source(t):
        bounds = [(0, W), (0, W), (0, L), (0, V), (1, t), (0, H)]
        base = [
            ((1, 2, 3, 0, 0, 0), W),
            ((1, 1, 1, 1, 0, 1), H),
            ((1, 1, 1, 1, 1, 0), t),
            ((0, 1, 2, 0, 0, 0), U),
            ((0, 1, 1, 0, 0, 0), K),
            ((0, 2, 3, 0, 0, 0), M),
            ((1, 1, 1, 1, 0, 0), V),
        ]
        return brion(bounds, base, [])

    x = source(V + 1)
    N = source(V + 2) - x
    return (N, (V + 1) * N - x)


def mixed5(body, g, u):
    """4320 times the degree bound on a five-coordinate intersection."""
    a, b, c = body
    x, y, z = g
    r, s, t = u
    q = 360 * (2 * a * b - b * b) - 330 * a * c + 85 * c * c

    def grad(i, j, ell_last):
        return (
            (720 * b - 330 * c) * i + 720 * (a - b) * j + (170 * c - 330 * a) * ell_last
        )

    cross = 720 * (x * s + r * y - y * s) - 330 * (x * t + r * z) + 170 * z * t
    return c**3 * cross + 3 * c**2 * (t * grad(*g) + z * grad(*u)) + 6 * c * z * t * q


def direct5(k, A, h, d):
    """One Hilbert difference for the chart retaining U3, with U4 eliminated."""
    a, b, c = (h - 1, d - 1, 3)
    if not (a > b > c and (k + 2) * a >= n - A + 1 and (k % 2 == 0)):
        raise ArithmeticError(
            "Exact check failed: a > b > c and (k + 2) * a >= n - A + 1 and (k % 2 == 0)"
        )
    dx = (720 * b - 330 * c) * c**3
    dy = 720 * (a - b) * c**3
    dz = 1080 * (2 * a * b - b * b) * c**2 - 1320 * a * c**3 + 425 * c**4
    return ((dx * h + dy * d + dz * 5) * (k + 2) ** 4 + 1079) // 1080


def volume(h, v, q):
    x = 360 * (2 * h * v - v * v) * q**3 - 330 * h * q**4 + 85 * q**5
    if not (h >= v >= q >= 6 and q % 6 == 0 and (x % 216 == 0)):
        raise ArithmeticError(
            "Exact check failed: h >= v >= q >= 6 and q % 6 == 0 and (x % 216 == 0)"
        )
    return x // 216


def cost(k, A, h, d, w):
    if w <= 4:
        a = max(h - 1, 3, (2**30 - A + k) // k)
        b = max(d - 1, 2)
        t = w - 2
        return (
            (k + 4) ** 4
            * (24 * t * t * (2 * a * b - b * b) - 24 * a * t**3 + 7 * t**4)
            // 8
        )
    return graph(k, A, h, d, w)


def exceptional(k, A, body):
    h, d, w = body
    if not (7 * h < k and h * k >= n - A + 1):
        raise ArithmeticError("Exact check failed: 7 * h < k and h * k >= n - A + 1")
    j = h * (2 * d - w) - d * d
    theta = Fraction(k * n, A)
    b1 = 2 * theta + 1
    b2 = b1 + 3 * theta**2
    v2 = 3 * w * w * j + 7 * w**4 // 8
    v1 = 3 * w * j + w**3
    return ceil(
        5 * h
        + (volume(*body) + v2) * (4 * k**3 + 2 * b2)
        + v1 * b2
        + (2 * h * d - d * d) * b1
    )


def alternative_population(H, V, W, L, U, moment=False):
    V = min(V, H)
    if min(V, W, L, U) < 0:
        return 0

    def F(q):
        if q > V:
            return 0
        x = V - q + 3
        y = (H + 1 - V) * comb(x, 3) + comb(x, 4)
        return y if not moment else q * y + 3 * ((H + 1 - V) * comb(x, 4) + comb(x, 5))

    def layer(r):
        lo = max(0, 2 * r - W, r - V)
        hi = min(r // 2, L)
        if hi < lo:
            return 0
        q = W - r + 1
        return F(r - hi) - F(r - lo + 1) - (hi - lo + 1) * (F(q) - F(q + 1))

    ans = 0
    for e in range(2):
        n = (U - e) // 2 + 1
        lines = [(0, 0), (4, 2 * e - W), (2, e - V), (1, 0), (0, L)]
        cuts = {0, n}
        for a, b in lines:
            for c, d in lines:
                if a > c:
                    p = (d - b) // (a - c)
                    cuts.update((j for j in (p, p + 1) if 0 < j < n))
        p = (W + 1 - V - e) // 2
        cuts.update((j for j in (p, p + 1) if 0 < j < n))
        cuts = sorted(cuts)
        for x, y in pairwise(cuts):
            w = y - x
            values = [layer(2 * i + e) for i in range(x, min(y, x + 6))]
            if w <= 6:
                ans += sum(values)
            else:
                ans += sum(values)
                for j in range(6):
                    ans += values[-1] * comb(w - 6 + j, j + 1)
                    values = [b - a for a, b in pairwise(values)]
    return ans


@cache
def compact_rank(m, W, L, H, U):
    """Exact enlarged local rank, omitting only the t cap."""
    if m <= 0:
        return 0
    bounds = [(0, W), (0, W), (0, L), (0, m - 1), (1, m), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 1), H),
        ((0, 0, 0, 1, 1, 0), m),
        ((0, 1, 2, 0, 0, 0), U),
    ]
    sub = [
        ((0, 0, 0, -3, 1, 0), 0),
        ((0, 0, 1, -2, 1, 0), L),
        ((3, 6, 9, 0, 1, 0), 3 * W),
        ((2, 4, 7, 0, 1, 0), 2 * W + L),
        ((0, 1, 3, 0, 1, 0), W),
        ((0, 2, 4, 0, 1, 0), W + L),
        ((3, 12, 18, 0, 4, 0), 6 * W),
        ((2, 8, 13, 0, 3, 0), 4 * W + L),
    ]
    for j, ell_last, b in ((0, 2, U), (2, 4, 2 * U), (1, 3, U + L)):
        sub.extend(
            [
                ((0, j, ell_last, -1, 1, 0), b),
                ((1, j + 2, ell_last + 3, 0, 1, 0), W + b),
                ((1, j + 4, ell_last + 6, 0, 2, 0), 2 * W + b),
            ]
        )
    return brion(bounds, base, sub)


@cache
def population(W, L, V, H, U=None):
    if min(W, L, V, H) < 0 or (U is not None and U < 0):
        return 0, 0
    bound = W if U is None else U
    result = sizes(W, L, min(V, H), H, bound, W, W)
    other = (
        alternative_population(H, V, W, L, bound),
        alternative_population(H, V, W, L, bound, True),
    )
    require(result == other, "independent production population/moment")
    return result


@cache
def rank(m, W, L, H, U=None):
    if U is None:
        return plainrank(m, W, L, H)
    return compact_rank(m, W, L, H, U)


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mixed(g, u, linear=False, last=None):
    h, d, w = g
    ell = (h - 1, d - 1, w - 2) if linear else (h, d, w + 2)
    require(ell[0] > ell[1] > ell[2] >= 3, "mixed chamber")
    require(k * ell[0] >= n - A + 1, "persistence scalar degree")
    num = mixed5(ell, g, u)
    scale = (k + 2) ** 3 if linear else 4 * k**3
    if last is not None and linear and ell[2] > 3:
        e = (1, 1, 3)
        ell1 = subtract(ell, e)
        u1 = subtract(u, tuple(last * t for t in e))
        require(min(u1) >= 0, "negative tail shift")
        num -= mixed5(ell1, subtract(g, e), u1)
        for unit in UNITS:
            require(
                mixed5(ell, unit, u) - mixed5(ell1, unit, u1) > 0,
                "retained price is not monotone in actual factor caps",
            )
    else:
        require(all(mixed5(ell, e, u) > 0 for e in UNITS), "mixed monotonicity")
    require(num > 0, "positive mixed degree")
    return ceil(F(scale * num, 4320))


Q = 1447277727
# w,last exponent,hlo,hhi,dlo,dhi,delta lo,delta hi,m,W,L,V,H,slope,b,U.
BASE_ROWS = {
    "E1": (
        6,
        1,
        2,
        560,
        2,
        9,
        9 * D,
        13 * D,
        400000,
        354358,
        97882,
        990000,
        90000000000,
        17200,
        5,
        None,
    ),
    "E2a": (
        6,
        1,
        235,
        245,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        58740,
        5,
        6213840,
    ),
    "E2b": (
        6,
        1,
        245,
        275,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        55500,
        5,
        None,
    ),
    "E2c": (
        6,
        1,
        275,
        560,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        48000,
        5,
        None,
    ),
    "E2d": (
        6,
        1,
        235,
        560,
        10,
        10,
        Q,
        13 * D,
        1000000,
        888400,
        245040,
        2432850,
        130000000000,
        40040,
        5,
        535000,
    ),
    "E3": (
        6,
        1,
        2,
        560,
        11,
        12,
        11 * D,
        13 * D,
        1000000,
        889890,
        245270,
        2385110,
        104000000000,
        40025,
        5,
        539201,
    ),
    "E4a": (
        5,
        1,
        283,
        305,
        15,
        15,
        15 * D,
        16 * D,
        10000000,
        10540000,
        2540000,
        23999000,
        24000000,
        49000,
        7,
        None,
    ),
    "E4b": (
        5,
        1,
        305,
        325,
        14,
        15,
        14 * D,
        16 * D,
        10000000,
        10540000,
        2540000,
        23999000,
        24000000,
        47000,
        7,
        None,
    ),
    "E5": (
        5,
        1,
        2,
        325,
        14,
        17,
        16 * D,
        18 * D,
        400000,
        425000,
        110000,
        972600,
        40000000000,
        18000,
        7,
        None,
    ),
    "E6": (
        6,
        1,
        2,
        560,
        2,
        9,
        4 * D,
        9 * D,
        400000,
        332333,
        91000,
        960600,
        40000000000,
        16401,
        4,
        None,
    ),
    "Q1": (
        6,
        2,
        2,
        560,
        2,
        9,
        4 * D,
        13 * D,
        50000,
        42942,
        6620,
        120301,
        150000000,
        1776,
        4,
        None,
    ),
    "Q2": (
        6,
        2,
        2,
        560,
        10,
        12,
        10 * D,
        13 * D,
        50000,
        45142,
        6808,
        121147,
        150000000,
        1735,
        5,
        None,
    ),
}
BOXES = [
    (282, 15),
    (305, 14),
    (325, 13),
    (358, 12),
    (393, 11),
    (450, 10),
    (500, 9),
    (560, 8),
]


def brute_population(W, L, V, H, U):
    N = J = 0
    for ell_last in range(min(L, V, W // 3) + 1):
        for j in range(min(V - ell_last, (W - 3 * ell_last) // 2) + 1):
            if j + 2 * ell_last > U:
                continue
            for i in range(min(V - j - ell_last, W - 2 * j - 3 * ell_last) + 1):
                for s in range(V - i - j - ell_last + 1):
                    t = s + i + j + ell_last
                    if t <= H:
                        N += H + 1 - t
                        J += t * (H + 1 - t)
    return N, J


def brute_local(m, W, L, V, H, U):
    if m <= 0:
        return 0
    answer = 0
    for ell_last in range(min(L, W // 3, H) + 1):
        for j in range(min((W - 3 * ell_last) // 2, H - ell_last) + 1):
            if j + 2 * ell_last > U:
                continue
            for i in range(min(W - 2 * j - 3 * ell_last, H - j - ell_last) + 1):
                for s in range(min(m - 1, H - i - j - ell_last) + 1):
                    t = s + i + j + ell_last
                    if V is not None and t > V:
                        continue
                    e = W - i - 2 * j - 3 * ell_last
                    f = L - ell_last
                    a = U - j - 2 * ell_last
                    p = min(s, e)
                    bb = min(2 * a, a + f, j + a)
                    gain = min(
                        3 * p,
                        2 * p + f,
                        (6 * e + 3 * i) // 4,
                        (4 * e + 2 * i + f) // 3,
                        e + i + f,
                        e + i + j,
                        p + bb,
                        (2 * e + i + bb) // 2,
                    )
                    answer += (H + 1 - t) * max(m - s - gain, 0)
    return answer


def direct_local(m, W, L, V, H, U):
    # Independent sparse substitution matrix over F_65537.
    prime = 65537
    answer = 0
    for scalar in range(H + 1):
        pivots = {}
        cap = min(V, H - scalar)
        for ell_last in range(min(L, cap, W // 3) + 1):
            for j in range(min(cap - ell_last, (W - 3 * ell_last) // 2) + 1):
                if j + 2 * ell_last > U:
                    continue
                for i in range(min(cap - j - ell_last, W - 2 * j - 3 * ell_last) + 1):
                    for s in range(cap - i - j - ell_last + 1):
                        terms = {}
                        for x in range(i + 1):
                            for y in range(j + 1):
                                for z in range(ell_last + 1):
                                    order = s + x + y + z
                                    if order >= m:
                                        continue
                                    v = (s + i - x, x + j - y, y + ell_last - z, z)
                                    key = (order, *v)
                                    terms[key] = terms.get(key, 0) + comb(i, x) * comb(
                                        j, y
                                    ) * comb(ell_last, z)
                        for shift0 in range(m):
                            col = {
                                (t + shift0, *es): c % prime
                                for (t, *es), c in terms.items()
                                if t + shift0 < m
                            }
                            while col:
                                pivot = min(col)
                                v = col[pivot]
                                if pivot not in pivots:
                                    inv = pow(v, prime - 2, prime)
                                    pivots[pivot] = {
                                        r: c * inv % prime for r, c in col.items()
                                    }
                                    break
                                for r, c in pivots[pivot].items():
                                    val = (col.get(r, 0) - v * c) % prime
                                    if val:
                                        col[r] = val
                                    elif r in col:
                                        del col[r]
        answer += len(pivots)
    return answer


def lattice4(v, last):
    # Count the five-coordinate box independently, summing U1 in closed form.
    H, V, W = v
    if min(H, V, W, last) < 0:
        return 0
    require(H >= V >= W, "control box chamber")
    total = 0
    for ell_last in range(min(last, W // 3) + 1):
        for j in range((W - 3 * ell_last) // 2 + 1):
            q = W - 3 * ell_last - 2 * j
            t = j + ell_last
            aa = V + 1 - t
            bb = 2 * H + 2 - V - t
            num = (
                (q + 1) * aa * bb
                - (aa + bb) * q * (q + 1) // 2
                + q * (q + 1) * (2 * q + 1) // 6
            )
            require(num % 2 == 0, "lattice parity")
            total += num // 2
    return total


def differences(xs):
    return [b - a for a, b in zip(xs, xs[1:])]


def independent_controls():
    count = 0
    matrices = 0
    for W in range(3, 9):
        for L in (0, 1, 2):
            for U in sorted({max(0, (W + L) // 2 - 1), (W + L) // 2}):
                V = W + 1
                H = V + 2
                m = 4
                expected = brute_population(W, L, V, H, U)
                require(population(W, L, V, H, U) == expected, "population enumeration")
                for v in (None, V):
                    actual = local(m, W, L, v, H, U, W, W)
                    require(
                        actual == brute_local(m, W, L, v, H, U), "local enumeration"
                    )
                    if v is None:
                        require(
                            actual == compact_rank(m, W, L, H, U),
                            "independent compact rank",
                        )
                count += 1
                if W <= 5 and L <= 1:
                    vv = 3
                    hh = 4
                    mm = 3
                    direct = direct_local(mm, W, L, vv, hh, U)
                    formula = local(mm, W, L, vv, hh, U, W, W)
                    require(direct == formula, "direct substitution matrix")
                    matrices += 1
    print(
        "independent populations/ranks", count, "direct matrices", matrices, flush=True
    )
    price_cases = [
        ((10, 7, 4), (6, 5, 6), (13, 9, 9), 2),
        ((13, 8, 4), (9, 6, 6), (18, 11, 12), 3),
        ((14, 9, 5), (10, 7, 7), (20, 13, 13), 3),
    ]
    for ell, g, u, L in price_cases:
        vals = []
        for r in range(24, 55, 6):
            v = tuple(r * x for x in ell)
            vals.append(
                lattice4(v, r)
                - lattice4(subtract(v, g), r - 1)
                - lattice4(subtract(v, u), r - L)
                + lattice4(subtract(subtract(v, g), u), r - L - 1)
            )
        dd = vals
        for _ in range(3):
            dd = differences(dd)
        e = (1, 1, 3)
        predicted = (
            F(
                mixed5(ell, g, u)
                - mixed5(
                    subtract(ell, e),
                    subtract(g, e),
                    subtract(u, tuple(L * x for x in e)),
                ),
                4320,
            )
            * 6**3
        )
        require(all(x == predicted for x in dd), "independent third differences")
        wrong = (
            F(mixed5(ell, g, u) - mixed5(subtract(ell, e), subtract(g, e), u), 4320)
            * 6**3
        )
        require(
            wrong != predicted, "countercheck must distinguish omitted auxiliary shift"
        )
        print("Hilbert difference", ell, g, u, L, predicted, flush=True)
    # A second specialization of the exact cone generating functions.
    controls = [
        (7, 8, 2, 12, 11),
        (31, 34, 7, 90, 80),
        (1000000, 889890, 245270, 104000000000, None),
    ]
    for m, W, L, H, V in controls:
        require(
            plainrank(m, W, L, H, V, k=101) == plainrank(m, W, L, H, V, k=103),
            "second cone specialization",
        )
    require(
        mixed((560, 12, 6), (104000000000, 2385110, 889890), True, 245270)
        == 132026450516196948724851273053988397500,
        "E3 retained price",
    )
    require(
        mixed((560, 12, 6), (104000000000, 2385110, 889890), True)
        == 136041226810569922465568051666272520000,
        "E3 old price",
    )
    print("all independent controls passed", flush=True)


def graph(k, A, h, d, w):
    """Single-factor degree including the extra separant coordinate at index six or seven."""
    if w <= 4:
        return cost(k, A, h, d, w)
    require(5 <= w <= 7, "Exact check: 5 <= w <= 7")
    c = w - 2
    b = max(d - 1, c + 1, 6)
    a = max(h - 1, b + 1, (n - A + k) // k)
    require(
        a > b > c >= 3 and (k + 1) * a >= n - A + 1,
        "Exact check: a > b > c >= 3 and (k + 1) * a >= n - A + 1",
    )
    dx = (720 * b - 330 * c) * c**3
    dy = 720 * (a - b) * c**3
    dz = 1080 * (2 * a * b - b * b) * c**2 - 1320 * a * c**3 + 425 * c**4
    m = 4 * (dx * h + dy * d + dz * w)
    if w >= 6:
        m += mixed5((a, b, c), (h, d, w), (h - 1, d - 1, w - 3))
    require(m > 0, "Exact check: m > 0")
    return (m * (k + 1) ** 4 + 4319) // 4320


def old_single(k, A, h, d, w, power):
    """Use the extra linear power bound, or the quadratic graph when necessary."""
    if w <= 4 or power == 2:
        require(w <= 7, "Exact check: w <= 7")
        return graph(k, A, h, d, w)
    require(power == 1 and 5 <= w <= 9, "Exact check: power == 1 and 5 <= w <= 9")
    c = w - 2
    b = max(d - 1, c + 1, 6)
    a = max(h - 1, b + 1, (n - A + k) // k)

    def direction(a, b, c, x, y, z):
        return (
            (720 * b - 330 * c) * c**3 * x
            + 720 * (a - b) * c**3 * y
            + (1080 * (2 * a * b - b * b) * c * c - 1320 * a * c**3 + 425 * c**4) * z
        )

    value = direction(a, b, c, h, d, w) - direction(
        a - 1, b - 1, c - 3, h - 1, d - 1, w - 3
    )
    require(value > 0, "Exact check: value > 0")
    return ((k + 1) ** 4 * value + 1079) // 1080


# Normalized five-volume with combined exponent cap u, in c >= 2u.
VOLUME_TERMS = [
    (30, (1, 1, 1, 2)),
    (-35, (1, 1, 0, 3)),
    (-15, (1, 0, 2, 2)),
    (20, (1, 0, 1, 3)),
    (F(-25, 8), (1, 0, 0, 4)),
    (-15, (0, 2, 1, 2)),
    (F(35, 2), (0, 2, 0, 3)),
    (5, (0, 0, 3, 2)),
    (-10, (0, 0, 2, 3)),
    (F(15, 2), (0, 0, 1, 4)),
    (F(-47, 16), (0, 0, 0, 5)),
]


def combined_derivative(body, *directions):
    terms = {e: F(c) for c, e in VOLUME_TERMS}
    for v in directions:
        nxt = {}
        for es, c in terms.items():
            for j, x in enumerate(v):
                if es[j] and x:
                    ee = list(es)
                    ee[j] -= 1
                    ee = tuple(ee)
                    nxt[ee] = nxt.get(ee, F(0)) + c * es[j] * x
        terms = nxt
    return sum(
        c * product_value(x**e for x, e in zip(body, es)) for es, c in terms.items()
    )


def product_value(xs):
    result = 1
    for x in xs:
        result *= x
    return result


def combined_direct(h, d, z=3):
    b = max(d - 1, 6)
    a = max(h - 1, b + 1, (n - A + k) // k)
    require(z in (2, 3), "combined factor class")
    body = (a, b, 4, z - 1)
    g = (h, d, 6, z)
    require(
        a > b > 4 and (k + 1) * a >= n - A + 1, "combined direct chamber/persistence"
    )
    require(
        all(
            combined_derivative(body, tuple(int(i == j) for i in range(4))) > 0
            for j in range(4)
        ),
        "combined direct monotonicity",
    )
    value = combined_derivative(body, g)
    simple = (
        (200 * b - 370) * h
        + 200 * (a - b) * d
        + 900 * a * b
        - 450 * b * b
        - 2220 * a
        + 2895
    )
    if z == 3:
        require(value == simple, "independent simplified direct polynomial")
    return ceil(F((k + 2) ** 4 * value, 5))


def combined_mixed(g, u, upper_combined, z=3):
    h, d, w = g
    require(w == 6, "combined mixed index")
    body = (h - 1, d - 1, 4, z - 1)
    gg = (*g, z)
    uu = (*u, 2 * ((upper_combined + 1) // 2))
    require(
        body[0] > body[1] > 4 and k * body[0] >= n - A + 1,
        "combined mixed chamber/persistence",
    )
    require(
        all(
            combined_derivative(body, tuple(int(i == j) for i in range(4)), uu) > 0
            for j in range(4)
        ),
        "combined mixed monotonicity",
    )
    return ceil(F((k + 2) ** 3 * combined_derivative(body, gg, uu), 20))


def combined_lattice(v):
    H, V, W, U = v
    if min(v) < 0:
        return 0
    require(H >= V >= W, "combined lattice chamber")
    total = 0
    for ell_last in range(min(W // 3, U // 2) + 1):
        for j in range(min((W - 3 * ell_last) // 2, U - 2 * ell_last) + 1):
            q = W - 3 * ell_last - 2 * j
            t = j + ell_last
            aa = V + 1 - t
            bb = 2 * H + 2 - V - t
            num = (
                (q + 1) * aa * bb
                - (aa + bb) * q * (q + 1) // 2
                + q * (q + 1) * (2 * q + 1) // 6
            )
            require(num % 2 == 0, "combined lattice parity")
            total += num // 2
    return total


def combined_controls():
    for ell, g, u in [
        ((10, 7, 4, 1), (6, 5, 6, 2), (13, 9, 9, 6)),
        ((10, 7, 4, 2), (6, 5, 6, 3), (13, 9, 9, 6)),
        ((13, 8, 4, 2), (9, 6, 6, 2), (18, 11, 12, 7)),
        ((14, 9, 4, 2), (10, 7, 6, 3), (20, 13, 13, 6)),
    ]:
        direct = []
        proper = []
        for r in range(24, 61, 6):
            v = tuple(r * x for x in ell)
            x = combined_lattice(v) - combined_lattice(subtract(v, g))
            direct.append(x)
            proper.append(
                x
                - combined_lattice(subtract(v, u))
                + combined_lattice(subtract(subtract(v, g), u))
            )
        for values, dirs, order, denom in [
            (direct, (g,), 4, 5),
            (proper, (g, u), 3, 20),
        ]:
            for _ in range(order):
                values = differences(values)
            predicted = combined_derivative(ell, *dirs) * 6**order / denom
            require(
                all(x == predicted for x in values),
                "independent combined Hilbert differences",
            )
            print("combined lattice differences", ell, dirs, values[0], flush=True)
    ell = (10, 7, 4, 2)
    g = (6, 5, 6, 3)
    u = (13, 9, 9, 5)
    bad = []
    for r in range(24, 61, 6):
        v = tuple(r * x for x in ell)
        bad.append(
            combined_lattice(v)
            - combined_lattice(subtract(v, g))
            - combined_lattice(subtract(v, u))
            + combined_lattice(subtract(subtract(v, g), u))
        )
    for _ in range(3):
        bad = differences(bad)
    wrong = combined_derivative(ell, g, u) * 6**3 / 20
    require(bad == [2322000] * 4 and wrong == 2301480, "odd-shift counterexample")
    print("odd-shift counterexample retained", bad[0], wrong, flush=True)
    abstract = 0
    for prices in product(range(4), repeat=3):
        for removed in product(range(4), repeat=3):
            for survivor in range(3):
                entries = [survivor + sum(removed[j:]) for j in range(3)]
                upper = envelope = 0
                for price, entry in zip(prices, entries):
                    nxt = max(price, envelope)
                    upper += (nxt - envelope) * (entry - survivor)
                    envelope = nxt
                require(dot(prices, removed) <= upper, "partial summation control")
                abstract += 1
    print("partial summation controls", abstract, flush=True)


def symbolic_ehrhart_controls():
    # Exact polynomial derivation, not interpolation of numeric samples.
    zero = (0,) * 6

    def const(x):
        return {zero: F(x)} if x else {}

    def var(i):
        return {tuple(int(i == j) for j in range(6)): F(1)}

    def add(*ps):
        out = {}
        for p in ps:
            for e, c in p.items():
                out[e] = out.get(e, 0) + c
        return {e: c for e, c in out.items() if c}

    def scale(p, c):
        return {e: x * c for e, x in p.items() if x * c}

    def mul(p, q):
        out = {}
        for e, c in p.items():
            for f, d in q.items():
                g = tuple(x + y for x, y in zip(e, f))
                out[g] = out.get(g, 0) + c * d
        return {e: c for e, c in out.items() if c}

    def power(p, n):
        out = const(1)
        for _ in range(n):
            out = mul(out, p)
        return out

    sums = [
        (1, 1),
        (0, F(1, 2), F(1, 2)),
        (0, F(1, 6), F(1, 2), F(1, 3)),
        (0, 0, F(1, 4), F(1, 2), F(1, 4)),
        (0, F(-1, 30), 0, F(1, 3), F(1, 2), F(1, 5)),
        (0, 0, F(-1, 12), 0, F(5, 12), F(1, 2), F(1, 6)),
    ]

    def sum_power(poly, axis, upper):
        out = {}
        for e, c in poly.items():
            exponent = e[axis]
            ee = list(e)
            ee[axis] = 0
            factor = add(
                *(scale(power(upper, r), a) for r, a in enumerate(sums[exponent]) if a)
            )
            out = add(out, mul({tuple(ee): c}, factor))
        return out

    def evaluate(poly, point):
        return sum(
            c * product_value(x**e for x, e in zip(point, es)) for es, c in poly.items()
        )

    h, b, c, u, j, ell_last = map(var, range(6))
    one = const(1)
    for exponent, coefficients in enumerate(sums):
        forward = add(*(scale(power(h, r), a) for r, a in enumerate(coefficients)))
        backward = add(
            *(scale(power(add(h, const(-1)), r), a) for r, a in enumerate(coefficients))
        )
        require(
            add(forward, scale(backward, -1)) == power(h, exponent),
            "Faulhaber symbolic identity",
        )
        require(
            evaluate(forward, (0,) * 6) == int(exponent == 0), "Faulhaber initial value"
        )
    aa = add(b, one, scale(j, -1), scale(ell_last, -1))
    bb = add(scale(h, 2), const(2), scale(b, -1), scale(j, -1), scale(ell_last, -1))
    q = add(c, scale(j, -2), scale(ell_last, -3))
    numerator = add(
        mul(add(q, one), mul(aa, bb)),
        scale(mul(add(aa, bb), mul(q, add(q, one))), F(-1, 2)),
        scale(mul(mul(q, add(q, one)), add(scale(q, 2), one)), F(1, 6)),
    )
    inner = sum_power(scale(numerator, F(1, 2)), 4, add(u, scale(ell_last, -2)))
    even = sum_power(inner, 5, scale(u, F(1, 2)))
    odd = sum_power(inner, 5, scale(add(u, const(-1)), F(1, 2)))
    top = {e: v for e, v in even.items() if sum(e) == 5}
    expected = {(*e, 0, 0): F(v, 120) for v, e in VOLUME_TERMS}
    require(top == expected, "symbolic combined volume")
    parity = add(even, scale(odd, -1))
    require(max(map(sum, parity)) == 3, "parity defect degree")
    require(
        {e: v for e, v in odd.items() if sum(e) >= 4}
        == {e: v for e, v in even.items() if sum(e) >= 4},
        "shared top two homogeneous parts",
    )
    for U in range(2, 10):
        for W in (2 * U, 2 * U + 3):
            point = (W + 7, W + 3, W, U, 0, 0)
            require(
                evaluate(even if U % 2 == 0 else odd, point)
                == combined_lattice(point[:4]),
                "symbolic Ehrhart enumeration",
            )
    print(
        "symbolic Faulhaber/volume/parity identities and 16 exact lattice controls passed",
        flush=True,
    )


PROFILE = "projected"
PRIMARY_M = 67
MARKINGS = {
    "retained": 321975000,
    "clipped": 321974982,
    "projected": 321974000,
    "joint": 321942000,
    "offcore": 321908206,
    "weighted": 321904953,
    "dual": 321890000,
}
B = BUDGET
ENTRIES = ((3500, 160, 64), (1170, 57, 16), (560, 32, 10))
AUX = ((5150, 290, 119), (42750, 2878, 1200), (330000, 5277, 2112))
AUXILIARIES = AUX
TALL_START = 139 * D // 10


def sum_vec(*args):
    return tuple(sum(t) for t in zip(*args, strict=True))


@cache
def first_round_projected(body, aux):
    """Project the two derivative products. Each entry prices one factor grade."""
    jet = (1, 1, 3)
    shift = (0, 0, 1)
    rho = sum_vec(jet, shift)
    G = sum_vec(body, shift)
    E = subtract(G, jet)
    L = subtract(E, jet)
    base = subtract(G, rho)
    for h, d, w in (
        aux,
        G,
        E,
        base,
        L,
        subtract(E, rho),
        subtract(L, rho),
        subtract(sum_vec(E, E, E), rho),
        subtract(sum_vec(E, E), L),
    ):
        require(h >= d >= w >= 0, "projection chamber")
    require(7 * body[0] < k and k * E[0] >= n - A + 1, "projection persistence")

    def one(v):
        # J(t)=[v,aux,t,t,t]. Apply cubic polarization to the last slots.
        def J(t):
            return mixed5(t, v, aux)

        def C(x, y, z):
            return F(
                J(sum_vec(x, y, z))
                - J(sum_vec(x, y))
                - J(sum_vec(x, z))
                - J(sum_vec(y, z))
                + J(x)
                + J(y)
                + J(z),
                6,
            )

        require(C(E, E, E) == J(E), "diagonal polarization")
        q = (
            J(E)
            + C(base, E, E)
            + C(base, subtract(E, rho), sum_vec(E, E, G)) / 4
            + C(base, subtract(E, rho), subtract(L, rho)) / 6
        )
        require(q > 0, "positive projected price")
        return q * (k + 4) ** 3 / 4320

    return tuple(one(v) for v in UNITS)


@cache
def prefix(s):
    envelope = (F(0),) * 3
    bound = F(0)
    for entry, u in zip(ENTRIES, AUX):
        g = subtract(entry, s)
        require(min(g) >= 0, "negative survivor residual")
        w = max(g[2] + 2, 3)
        d = max(g[1], w + 1)
        h = max(g[0], d + 1, 8)
        require(
            h > d > w >= 3 and k * h >= n - A + 1, "reservation chamber/persistence"
        )
        v = tuple(F(4 * k**3 * mixed5((h, d, w), e, u), 4320) for e in UNITS)
        require(min(v) > 0, "negative partial summation price")
        if (
            PROFILE in ("projected", "joint", "offcore", "weighted", "dual")
            and entry == ENTRIES[0]
        ):
            contracted = (g[0] + s[0] % 20, g[1], g[2])
            cheaper = first_round_projected(contracted, u)
            require(
                all(0 < c < old for c, old in zip(cheaper, v, strict=True)),
                "early monotonicity",
            )
            v = cheaper
        nxt = tuple(max(x, y) for x, y in zip(v, envelope))
        bound += dot(subtract(nxt, envelope), g)
        envelope = nxt
    return exceptional(k, A, (*ENTRIES[0][:2], ENTRIES[0][2] + 2)) + ceil(bound)


@cache
def complete_direct(h, d, w, a, z):
    price = old_single(k, A, h, d, w, a)
    if a == 1 and w >= 5 and z == 2:
        price = min(price, eliminated(h, d, w))
    if (w, a, z) == (6, 1, 3):
        price = min(price, combined_direct(h, d, 3))
    return prefix((h, d, w)) + price


@cache
def direct_limit(d, w, a, z):
    good = [h for h in range(d, 561) if complete_direct(h, d, w, a, z) <= B]
    end = max(good, default=d - 1)
    require(good == list(range(d, end + 1)), "direct region is not an initial interval")
    return end


@cache
def capped_population(H, V, W, L, U):
    return population(W, L, V, H, U)[0]


def eliminated(h, d, w):
    c = w - 2
    b = max(d - 1, c + 1)
    a = max(h - 1, b + 1, 6)
    M0 = c - 1
    M1 = F(c * (c - 1), 2)
    M2 = F(2 * c**3 - 3 * c * c + 2 * c - 1, 6)
    volume = 24 * ((a * b - F(b * b, 2)) * M0 - a * M1 + M2 / 2)
    require(volume > 0, "exact certificate invariant")
    return ceil((k + 4) ** 4 * volume)


def eliminated_volume(a, b, weight):
    """Normalized four-volume with second-jet exponent at most one."""
    return 12 * (weight - 1) * (2 * a * b - b * b - a * weight) + 2 * (
        2 * weight**3 - 3 * weight**2 + 2 * weight - 1
    )


def eliminated_population(a, b, weight, m):
    result = 0
    for j0 in range(m + 1):
        for i0 in range(m * weight - 2 * j0 + 1):
            t = i0 + j0
            result += (m * b - t + 1) * (2 * m * a + 2 - m * b - t) // 2
    return result


def uniform_profiles():
    joint = PROFILE in ("joint", "offcore", "weighted", "dual")
    offcore = PROFILE in ("offcore", "weighted", "dual")
    return [
        ("Primary", PRIMARY_M, 64, ENTRIES[0][0], 16, 32, []),
        ("EarlyH", 121, 119, 4900, 29, 60, [(1171, 1, 3, 4)]),
        (
            "EarlyDI",
            121,
            119,
            AUX[0][0],
            29,
            60 if offcore else 61,
            [(58, 58, 3, 58), (6, 6, 17, 6)],
        ),
        (
            "Middle",
            1200,
            1200,
            42750,
            300,
            630,
            [(561, 1, 3, 4), (33, 33, 3, 33), (4, 4, 11, 4)],
        ),
        ("Peel", 2200, 2112, AUX[2][0], 528, 1118 if offcore else 1122, [(3, 3, 8, 4)]),
        (
            "TallLinear",
            12000,
            11490,
            65000000 if PROFILE == "dual" else 50000000 if joint else 40000000,
            2959,
            6000,
            [
                (3, 3, 7, F(8) if offcore else F(15, 2)),
                (2, 2, 6, F(15) if joint else F(139, 10)),
            ],
        ),
        ("TallQuadratic", 12000, 11490, 20000000, 2959, 6213, [(2, 2, 6, 13, 2)]),
        (
            "TallFive",
            12000,
            11490,
            100000000,
            2959,
            5900,
            [(2, 2, 5, 19 if joint else 18)],
        ),
        (
            "Short",
            6000,
            6060,
            113000 if PROFILE == "dual" else 112000,
            1515,
            3143,
            [
                (326, 13, 5, 13),
                (359, 12, 5, 12),
                (394, 11, 5, 11),
                (451, 10, 5, 10),
                (501, 9, 5, 9),
            ],
        ),
    ]


def check_uniform():
    caps = {}
    comparisons = 0
    for name, m, W, H, L, U, cs in uniform_profiles():
        V = (m * A - 1) // D
        require(
            H >= V >= W >= 3 * L and V >= m + W and (max(H, m * A) < P),
            "exact certificate invariant",
        )
        N, J = population(W, L, V, H, U)
        R = rank(m, W, L, H, U)
        surplus = m * A * N - D * J - n * R
        require(surplus > 0, (name, "source", surplus))
        caps[name] = (H, V, W)
        for x, y, z, b, *args in cs:
            power, eta = args + [1, A - D][len(args) :]
            require(b >= max(y, 4) and 0 < eta <= A - D, "exact certificate invariant")
            loss = 0
            for r in range(
                1, min(H // x, V // y, W // z, L // power, U // (2 * power)) + 1
            ):
                vv = min(V - r * y, (m * A - 1 - r * int(b * D) - (r - 1) * eta) // D)
                if vv < 0:
                    break
                loss += eta * capped_population(
                    H - r * x, vv, W - r * z, L - r * power, U - 2 * r * power
                )
            require(0 < loss < surplus, (name, x, y, z, b, surplus - loss))
            comparisons += 1
            print("uniform-cut", name, (x, y, z, str(b)), surplus - loss, flush=True)
        print("source", name, (H, V, W, L, U), surplus, flush=True)
    require(caps["Primary"] == ENTRIES[0], "exact certificate invariant")
    require(
        tuple((caps[x] for x in ("EarlyDI", "Middle", "Peel"))) == AUXILIARIES,
        "exact certificate invariant",
    )
    return (caps, comparisons)


def signed_profiles():
    rows = {name: r[:15] for name, r in BASE_ROWS.items()}
    r = rows["E3"]
    rows["E3x"] = (
        *r[:4],
        13,
        14 if PROFILE in ("joint", "offcore", "weighted", "dual") else 13,
        13 * D,
        TALL_START,
        *r[8:12],
        90000000000,
        39000,
        5,
    )
    selected = {
        name: 3 for name in ("E1", "E2b", "E2c", "E2d", "E3", "E3x", "E6", "E4a", "E4b")
    }
    rows.pop("E2a")
    caps = {}
    if PROFILE != "retained":
        selected["E5"] = 3
    if PROFILE in ("projected", "joint", "offcore", "weighted", "dual"):
        for name in ("E2b", "E2c"):
            row = rows[name]
            rows[name] = (*row[:7], 1448000000, *row[8:])
        row = rows["E2d"]
        rows["E2d"] = (*row[:6], 1448000000, *row[7:])
    optimized = {
        "E1": (400000, 359592, 97049, 986948, 90000000000, 178210, 17239),
        "E2d": (1000000, 911025, 242472, 2431403, 130000000000, 443966, 40107),
        "E3": (1000000, 912499, 240855, 2382681, 105000000000, 443734, 40131),
        "E3x": (1000000, 930449, 244465, 2307657, 90000000000, 451232, 37564),
        "E6": (400000, 341669, 88270, 963350, 40000000000, 170110, 16440),
        "E5": (400000, 437908, 111653, 953295, 40000000000, 218954, 17469),
    }
    if PROFILE not in ("projected", "joint", "offcore", "weighted", "dual"):
        optimized["E3"] = (
            1000000,
            912499,
            240855,
            2382681,
            104000000000,
            443734,
            40131,
        )
    if PROFILE == "retained":
        optimized["E5"] = (400000, 437908, 111653, 953295, 40000000000, 0, 17469)
    for name in ("E1", "E2d", "E3", "E3x"):
        row = rows[name]
        rows[name] = (*row[:7], TALL_START, *row[8:])
    for name, params in optimized.items():
        m, W, L, V, H, U, i = params
        row = rows[name]
        rows[name] = (*row[:8], m, W, L, V, H, i, row[-1])
        caps[name] = U
    for name in selected:
        caps.setdefault(name, rows[name][9] // 2)
    rows["J7"] = (
        7,
        1,
        3,
        560,
        3,
        7,
        4 * D + 3,
        15 * D // 2,
        50000,
        42942,
        12000,
        120301,
        150000000,
        1776,
        4,
    )
    rows["K7"] = (
        7,
        2,
        3,
        560,
        3,
        7,
        4 * D + 3,
        15 * D // 2,
        50000,
        42942,
        6620,
        120301,
        150000000,
        1776,
        4,
    )
    if PROFILE in ("joint", "offcore", "weighted", "dual"):
        e5 = rows["E5"]
        rows["E5"] = (*e5[:5], 18, e5[6], 19 * D, *e5[8:])
    if PROFILE in ("offcore", "weighted", "dual"):
        for name in ("J7", "K7"):
            row = rows[name]
            rows[name] = (*row[:7], 8 * D, *row[8:])
        # Split E1 on its weighted grade and use the E4b source for E4a.
        er, lr = rows["E1"], rows["E2c"]
        split = 43 * D // 4 if PROFILE in ("weighted", "dual") else 21 * D // 2
        rows["E1low"] = (*er[:7], split, *lr[8:])
        caps["E1low"] = lr[9] // 2
        selected["E1low"] = 3
        rows["E1"] = (*er[:6], split, *er[7:])
        er, lr = rows["E4a"], rows["E4b"]
        rows["E4a"] = (*er[:8], *lr[8:])
        caps["E4a"] = lr[9] // 2
        qr = rows["Q2"]
        rows["Q2high"] = (*qr[:4], 11, 12, 11 * D, *qr[7:13], 1720, qr[14])
        rows["Q2"] = (*qr[:5], 10, *qr[6:])
    if PROFILE in ("weighted", "dual"):
        # Changing V only for degree twelve preserves the original
        # degree-eleven contact schedule and all of its charges.
        er = rows["E3"]
        rows["E3"] = (*er[:5], 11, *er[6:])
        rows["E3twelve"] = (*er[:4], 12, 12, 12 * D, *er[7:11], 2342681, *er[12:])
        caps["E3twelve"] = caps["E3"]
        selected["E3twelve"] = 3
    if PROFILE == "dual":
        er = rows["E1"]
        rows["E1"] = (*er[:-2], 16705, er[-1])
    result = []
    for name, row in rows.items():
        if name == "E6":
            result.append((name, (*row[:5], 7, *row[6:]), 3, caps[name]))
            result.append(
                (
                    "E6eight",
                    (
                        6,
                        1,
                        2,
                        560,
                        8,
                        8,
                        8 * D,
                        9 * D,
                        400000,
                        382420,
                        92511,
                        966656,
                        27000 * 560,
                        10890,
                        4,
                    ),
                    3,
                    181529,
                )
            )
        else:
            result.append((name, row, selected.get(name), caps.get(name)))
    return result


def check_adaptive(name, row, z, U):
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, unused, i, b = row
    worst = None
    count = 0
    for d in range(dl, dh + 1):
        left = max(x, d, direct_limit(d, w, a, z) + 1)
        require(
            left <= y and max(lo, d * D, 4 * D + 3) <= D + 3 * A <= hi,
            "adaptive domain",
        )
        for h in sorted({left, y}):
            H = 27000 * h
            require(H - h >= max(V, m + b * i + W), "affine height")
            require(
                max(H, (m + b * i) * A) < P and i % 3 == 0,
                "adaptive characteristic/slope",
            )
            N, J = population(W, L, V, H, U)
            PP, K = population(W - w, L - a, V - d, H - h, U - z)
            dim = N - PP
            require(dim > 0, "adaptive quotient dimension")
            for g in range(b + (m + i - 1) // i + 1):
                q = m + i * (b - g)
                rr = rank(q, W, L, H, U) - rank(q - g, W - w, L - a, H - h, U - z)
                for delta in sorted({max(lo, d * D, 4 * D + 3), hi, D + 3 * A}):
                    eta = min(A - D, F(delta - 4 * D, 3))
                    M = (m + b * i) * A - i * (delta + eta)
                    require(M > 0, "adaptive weighted degree")
                    val = dim * M + PP * delta - D * (J - K) - n * rr
                    require(val > 0, (name, h, d, delta, g, val))
                    item = (F(val, m * dim), h, d, delta, g)
                    worst = item if worst is None else min(worst, item)
                    count += 1
    fee = min(
        mixed((y, max(dh, w + 3), w), (27000 * y, V, W), True, L),
        combined_mixed((y, max(dh, w + 3), w), (27000 * y, V, W), U, z),
    )
    require(prefix((0, 0, 0)) + fee < B, "adaptive fee")
    print("signed adaptive", name, count, worst, fee, flush=True)
    return count, fee


def check_signed(name, row, z, U, certificates=None):
    if name == "E6eight":
        return check_adaptive(name, row, z, U)
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    zz = z or 0
    replaced = set()
    require(
        H - y >= max(V, m + i * b + W) and i > 0 and (b != 4 or i % 3 == 0),
        "exact certificate invariant",
    )
    require(max(H, (m + i * b) * A) < BUDGET * 2**128, "exact certificate invariant")

    def rank(q, ww, ll, hh, uu):
        return (
            plainrank(q, ww, ll, hh) if z is None else compact_rank(q, ww, ll, hh, uu)
        )

    def pop(ww, ll, vv, hh, uu):
        return (
            population(ww, ll, vv, hh) if z is None else population(ww, ll, vv, hh, uu)
        )

    up = None if z is None else U - z
    N, J = pop(W, L, V, H, U)
    losses = []
    for g in range((m + i - 1) // i + b + 1):
        q = m + i * (b - g)
        R = rank(q, W, L, H, U)
        r0 = rank(q - g, W - w, L - a, H, up)
        r1 = rank(q - g, W - w, L - a, H - 1, up)
        require(r0 >= r1 >= 0, "exact certificate invariant")
        losses.append((R - r0, r0 - r1))
    require(losses[-1] == (0, 0), "exact certificate invariant")
    count = 0
    worst = None
    for d in range(dl, dh + 1):
        left = max(x, d, direct_limit(d, w, a, zz) + 1)
        if left > y:
            continue
        P0, K0 = pop(W - w, L - a, V - d, H, up)
        P1, K1 = pop(W - w, L - a, V - d, H - 1, up)
        for h in sorted({left, y}):
            P = P0 - h * (P0 - P1)
            K = K0 - h * (K0 - K1)
            dim = N - P
            ends = {max(lo, d * D, 4 * D + 3), hi}
            if b == 4 and min(ends) <= D + 3 * A <= hi:
                ends.add(D + 3 * A)
            for delta in sorted(ends):
                require(d * D <= delta <= hi, "exact certificate invariant")
                eta = min(A - D, F(delta - 4 * D, 3)) if b == 4 else A - D
                M = (m + b * i) * A - i * (delta + eta)
                require(M > 0 and dim > 0, "exact certificate invariant")
                for g, (r0, r1) in enumerate(losses):
                    val = dim * M + P * delta - D * (J - K) - n * (r0 + h * r1)
                    if val <= 0:
                        # These are genuine failures of the old pointwise test.
                        # Require a verified alternate section for this entire row.
                        cert = (
                            None
                            if certificates is None
                            else certificates.get((name, d))
                        )
                        require(
                            cert is not None and cert[0][0] <= h <= cert[0][1],
                            (name, z, h, d, delta, g, val, F(val, m * dim)),
                        )
                        replaced.add(d)
                    item = (F(val, m * dim), h, d, delta, g)
                    worst = item if worst is None else min(worst, item)
                    count += 1
    gg = (y, max(dh, w + 3), w)
    uu = (H, V, W)
    fee = mixed(gg, uu, a == 1, L if a == 1 else None)
    if (w, a) == (6, 1) and z is not None:
        fee = min(fee, combined_mixed(gg, uu, U, z))
    if replaced:
        for dd in replaced:
            require(certificates[name, dd][1] == fee, ("coefficient tariff", name, dd))
        # A fixed factor has one actual jet degree. In the two-root
        # alternative, pay for the family on C in addition to the proper cut.
        fee += max(certificates[name, dd][2] for dd in replaced)
        print(
            "pointwise test failed, aggregate/section certificate used",
            name,
            sorted(replaced),
            flush=True,
        )
    require(prefix((0, 0, 0)) + fee <= B, (name, "price", fee))
    print(
        "signed", name, z, "comparisons", count, "worst", worst, "fee", fee, flush=True
    )
    return (count, fee)


def check_coverage(caps, rows, fees):
    ordinary = prefix((0, 0, 0))
    late = [
        mixed((560, 32, w), caps[name])
        for w, name in (
            (7, "TallLinear"),
            (6, "TallQuadratic"),
            (5, "TallFive"),
            (5, "Short"),
        )
    ]
    require(ordinary + max(late + fees) <= B, "exact certificate invariant")
    peak = (ordinary + max(late + fees), "auxiliary")
    counts = [0, 0]
    for w in range(3, 8):
        for a in range(1, w // 3 + 1):
            for z in range(2 * a, (w + a) // 2 + 1):
                for d in range((w + 2) // 3, 33):
                    intervals = []
                    for name, m, W, H, L, U, cs in uniform_profiles()[5:]:
                        if name == "Short" and w != 5:
                            continue
                        for x, y, ww, b, *args in cs:
                            power, eta = args + [1, A - D][len(args) :]
                            if d >= y and w >= ww and (a >= power):
                                intervals.append(
                                    (int(b * D), PRIMARY_M * A - 1, x, 560)
                                )
                    for name, row, zr, U in rows:
                        rw, ra, x, y, dl, dh, lo, hi, *_ = row
                        if (
                            (w, a) == (rw, ra)
                            and (zr is None or zr == z)
                            and (dl <= d <= dh)
                        ):
                            intervals.append(
                                (
                                    max(lo, d * D),
                                    hi,
                                    max(x, d, direct_limit(d, w, a, zr or 0) + 1),
                                    y,
                                )
                            )
                    intervals.sort()
                    for h in range(d, 561):
                        bill = complete_direct(h, d, w, a, z)
                        if bill <= B:
                            counts[0] += 1
                            peak = max(peak, (bill, f"direct {h} {d} {w} {a} {z}"))
                            continue
                        start = max(4 * D + 3, d * D)
                        for lo, hi, x, y in intervals:
                            if x <= h <= y and lo <= start:
                                start = max(start, hi + 1)
                        require(start >= PRIMARY_M * A, (h, d, w, a, z, start))
                        counts[1] += 1

    def small(h, d, w):
        return cost(k, A, h, d, w) if 1 <= d <= h else 0

    pre = {}
    for h in range(561):
        for d in range(33):
            pre[h, d] = max(
                pre.get((h - 1, d), 0), pre.get((h, d - 1), 0), small(h, d, 3)
            )
    pair = max(
        2 * pre[560, 32],
        max(
            (
                small(h, d, 4) + pre[560 - h, 32 - d]
                for d in range(2, 33)
                for h in range(d, 561)
            )
        ),
    )
    require(ordinary + pair <= B, "exact certificate invariant")
    peak = max(peak, (ordinary + pair, "pair"))
    print(
        "coverage",
        counts,
        "shapes",
        sum(counts),
        "prefix",
        ordinary,
        "pair",
        pair,
        flush=True,
    )
    print("maximum complete bill", peak, "spare", B - peak[0], flush=True)
    return (counts, peak)


def projected_controls():
    """Directly polarize the quintic volume, independently of the cubic shortcut."""

    def full(*dirs):
        require(len(dirs) == 5, "quintic arity")
        value = 0
        for use in product((0, 1), repeat=5):
            a, b, c = sum_vec(
                (0, 0, 0), *(v for v, bit in zip(dirs, use, strict=True) if bit)
            )
            value += (
                (-1) ** (5 - sum(use))
                * c**3
                * (360 * (2 * a * b - b * b) - 330 * a * c + 85 * c**2)
            )
        return F(value, 216 * 120)

    for s in ((0, 0, 0), (249, 10, 6), (219, 11, 6), (522, 21, 5), (560, 32, 7)):
        a, b, c = subtract(ENTRIES[0], s)
        a += s[0] % 20
        E = (a - 1, b - 1, c - 2)
        G0 = (a - 1, b - 1, c - 3)
        prices = first_round_projected((a, b, c), AUX[0])
        for v, price in zip(UNITS, prices, strict=True):

            def term(x, y, z):
                return full(v, AUX[0], x, y, z)

            ans = (
                term(E, E, E)
                + term(G0, E, E)
                + term(G0, (a - 2, b - 2, c - 6), (3 * a - 2, 3 * b - 2, 3 * c - 3)) / 4
                + term(G0, (a - 2, b - 2, c - 6), (a - 3, b - 3, c - 9)) / 6
            )
            require(ans * (k + 4) ** 3 == price, "quintic and cubic prices disagree")
    print("quintic polarization checks", 15, flush=True)


def failed_narrow_control():
    """A full-size search candidate fails at contact 15, beyond the discovery range."""
    aa = 321950000
    m, W, L, V, U, i, b = 1000000, 1022509, 223411, 2363533, 488400, 5676, 5
    h, d, g = 560, 10, 15
    H = 9706 * h
    delta = 1447277727
    require(H - h >= max(V, m + b * i + W) and g <= d + 6, "negative-control chamber")
    N, J = population(W, L, V, H, U)
    PP, K = population(W - 6, L - 1, V - d, H - h, U - 3)
    dim = N - PP
    q = m + i * (b - g)
    loss = rank(q, W, L, H, U) - rank(q - g, W - 6, L - 1, H - h, U - 3)
    cutoff = (m + b * i) * aa - i * (delta + aa - D)
    value = dim * cutoff + PP * delta - D * (J - K) - n * loss
    require(
        value < 0 and value // (m * dim) == -116433, "missed-contact negative control"
    )
    print(
        "negative control: candidate rejected at contact 15; normalized floor",
        value // (m * dim),
        flush=True,
    )


def sharpness_controls():
    """Exact dominance and attainability in the projected three-round ledger."""
    require(
        PROFILE in ("projected", "offcore", "weighted", "dual")
        and A == MARKINGS[PROFILE],
        "fixed price profile",
    )
    largest = [F(0)] * 3
    count = 0

    def test(s):
        nonlocal count
        g = subtract(ENTRIES[0], s)
        require(g[0] >= g[1] >= g[2] >= 3, "incompatible single-factor grades")
        early = first_round_projected(sum_vec(g, (s[0] % 20, 0, 0)), AUX[0])
        for entry, aux in zip(ENTRIES[1:], AUX[1:], strict=True):
            h, d, w = subtract(entry, s)
            w = max(w + 2, 3)
            d = max(d, w + 1)
            h = max(h, d + 1, 8)
            for i, e in enumerate(UNITS):
                later = F(4 * k**3 * mixed5((h, d, w), e, aux), 4320)
                require(0 < 2 * later < early[i], "loss of strict early dominance")
                largest[i] = max(largest[i], later / early[i])
        count += 1

    test((0, 0, 0))
    for w in range(3, 8):
        for d in range((w + 2) // 3, 33):
            for h in range(d, 561):
                test((h, d, w))
    require(count == 84322, "projection of shape census")
    print("distinct triples including empty reservation", count)
    print(
        "maximal later / Early price, rounded up in parts per million",
        [ceil(x * 10**6) for x in largest],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--only", choices=["uniform", "signed", "controls", "sharpness", "coefficients"]
    )
    mode.add_argument("--row", help="check a signed row of the selected profile")
    parser.add_argument("--agreements", type=int)
    parser.add_argument("--profile", choices=tuple(MARKINGS), default="projected")
    args = parser.parse_args()
    global A, PROFILE, AUX, AUXILIARIES, TALL_START, ENTRIES, PRIMARY_M
    PROFILE = args.profile
    PRIMARY_M = 66 if PROFILE in ("offcore", "weighted", "dual") else 67
    ENTRIES = (
        (3678, 158, 64)
        if PROFILE == "dual"
        else (3619, 158, 64)
        if PROFILE == "weighted"
        else (3607, 158, 64)
        if PROFILE == "offcore"
        else (3500, 160, 64),
        (1170, 57, 16),
        (560, 32, 10),
    )
    AUX = AUXILIARIES = ((5150, 290, 119), (42750, 2878, 1200), (330000, 5277, 2112))
    TALL_START = 139 * D // 10
    if args.row and args.row not in {name for name, *_ in signed_profiles()}:
        parser.error("row absent from selected profile")
    A = MARKINGS[PROFILE] if args.agreements is None else args.agreements
    require(k < A <= n, "agreement range")
    certificates = None
    if PROFILE in ("joint", "offcore", "weighted", "dual"):
        if __package__:
            from . import eighth_contact_sections as sections
        else:
            import eighth_contact_sections as sections
        require((n, D) == (sections.n, sections.D), "coefficient parameters")
        AUX = AUXILIARIES = (
            (5200, 290, 119),
            (42750, 2878, 1200),
            (341000, 5277, 2112),
        )
        TALL_START = 15 * D
        if PROFILE in ("offcore", "weighted", "dual"):
            AUX = AUXILIARIES = (
                (5338, 290, 119),
                (42750, 2878, 1200),
                (377360, 5276, 2112),
            )
        if PROFILE == "weighted":
            AUX = AUXILIARIES = (
                (5353, 290, 119),
                (42750, 2878, 1200),
                (381647, 5276, 2112),
            )
        if PROFILE == "dual":
            AUX = AUXILIARIES = (
                (5420, 290, 119),
                (42750, 2877, 1200),
                (402485, 5276, 2112),
            )
        certificates = sections.verify(
            A,
            signed_profiles(),
            population,
            plainrank,
            compact_rank,
            mixed,
            combined_mixed,
            direct_limit,
            offcore=PROFILE in ("offcore", "weighted", "dual"),
            weighted=PROFILE == "weighted",
            dual=PROFILE == "dual",
            prime=P,
        )
    if args.only == "coefficients":
        require(
            certificates is not None,
            "select --profile joint, offcore, weighted or dual for coefficient checks",
        )
        return
    require(BUDGET == 154095187621958656428822154526901524485, "BLS budget")
    if args.only == "sharpness":
        sharpness_controls()
        return
    if args.only == "controls":
        independent_controls()
        combined_controls()
        symbolic_ehrhart_controls()
        projected_controls()
        failed_narrow_control()
        if PROFILE in ("offcore", "weighted"):
            sections.e1_tail_schedule_controls(
                A,
                signed_profiles(),
                population,
                compact_rank,
                direct_limit,
                mixed,
                combined_mixed,
                prefix,
                B,
            )
        return
    if args.only == "uniform":
        check_uniform()
        return
    rows = signed_profiles()
    if args.row:
        for name, row, z, U in rows:
            if name == args.row:
                check_signed(name, row, z, U, certificates)
        return
    if args.only == "signed":
        for name, row, z, U in rows:
            check_signed(name, row, z, U, certificates)
        return
    caps, uc = check_uniform()
    fees = []
    count = 0
    for name, row, z, U in rows:
        c, f = check_signed(name, row, z, U, certificates)
        count += c
        fees.append(f)
    counts, peak = check_coverage(caps, rows, fees)
    require(sum(counts) == 183828, "shape census")
    if PROFILE == "dual" and A == MARKINGS["dual"]:
        require((uc, count) == (16, 18040), ("dual comparison census", uc, count))
        require(counts == [98841, 84987], "dual shape census")
        require(
            peak == (154092244649414417691014885355319220003, "direct 75 10 7 2 4"),
            "dual maximum bill",
        )
    elif PROFILE == "weighted" and A == MARKINGS["weighted"]:
        require((uc, count) == (16, 18040), ("weighted comparison census", uc, count))
        require(counts == [98877, 84951], "weighted shape census")
        require(
            peak == (154079670539224009268939627684183409292, "direct 272 16 5 1 3"),
            "weighted maximum bill",
        )
    elif PROFILE == "offcore" and A == MARKINGS["offcore"]:
        require((uc, count) == (16, 18040), "off-core comparison census")
        require(counts == [98882, 84946], "off-core shape census")
        require(
            peak == (154093508411226479031451819198004999490, "direct 197 12 6 1 3"),
            "off-core maximum bill",
        )
    elif A == MARKINGS["joint"] and PROFILE == "joint":
        require((uc, count) == (16, 11120), "joint comparison census")
        require(counts == [98918, 84910], "joint shape census")
        require(
            peak == (154094767852861737136561806773097593691, "direct 65 19 6 2 4"),
            "joint maximum bill",
        )
    elif A == MARKINGS[PROFILE]:
        require((uc, count) == (16, 10864), "comparison census")
        if PROFILE == "projected":
            require(
                counts == [98921, 84907] and peak[1] == "direct 522 21 5 1 2",
                "projected profile",
            )
        else:
            old_max = {
                "retained": 154080443274017216218772353249116625279,
                "clipped": 154080443274017274658056567288491671547,
            }
            require(
                counts == [98452, 85376]
                and peak == (old_max[PROFILE], "direct 469 4 6 1 3"),
                "retained profiles",
            )
    print(
        "PASS agreements",
        A,
        "safe errors",
        n - A,
        "first failure at least",
        n - A + 1,
        "uniform cuts",
        uc,
        "signed or coefficient cases"
        if PROFILE in ("joint", "offcore", "weighted", "dual")
        else "signed comparisons",
        count,
        flush=True,
    )


if __name__ == "__main__":
    main()
