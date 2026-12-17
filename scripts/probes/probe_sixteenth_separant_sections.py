#!/usr/bin/env python3
"""Exact complete rate-sixteenth certificate with proper separant sections.

Standard library only; no imports from probes, saved counts, or assertions.
The lattice kernel and existing accounting are reused verbatim in selected
small definitions from the explicit-error retained-cascade verifier and
pp26-clips; all numeric comparisons are recomputed. Geometry is written.
"""

from fractions import Fraction
from fractions import Fraction as F
from functools import cache
from itertools import product, pairwise
from math import comb, gcd, ceil
import itertools
import argparse

n = 2**30
k = 2**26
D = k - 1
A = 213711000
CONTACT_MODE = False
LOW_START = 457
LOW_END = 620
EIGHT_END = 19
NINE_END = 13
FRONTIER_MODE = False
JOINT_MODE = False
REBATES = {}
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
g0, g1, g2 = (6063, 238, 88), (2200, 85, 22), (1350, 42, 10)
POPULATION_CASES = set()
COUNT_CASES = set()


def trans(h, d, c):
    j = (c + 1) // 3
    return [(h + 1, 1, 3, 4), (d + 1, d + 1, 3, d + 1), (j, j, c - 1, max(4, j))]


DIM = 6
index_grade = tuple((tuple((int(i == j) for j in range(DIM))) for i in range(DIM)))
UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)))


@cache
def inverse(rows):
    a = [list(x + y) for x, y in zip(rows, index_grade)]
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
    for e, (lo, hi) in zip(index_grade, bounds):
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

    def grad(i, j, ell):
        return (720 * b - 330 * c) * i + 720 * (a - b) * j + (170 * c - 330 * a) * ell

    cross = 720 * (x * s + r * y - y * s) - 330 * (x * t + r * z) + 170 * z * t
    return c**3 * cross + 3 * c**2 * (t * grad(*g) + z * grad(*u)) + 6 * c * z * t * q


def volume(h, v, q):
    x = 360 * (2 * h * v - v * v) * q**3 - 330 * h * q**4 + 85 * q**5
    if not (h >= v >= q >= 6 and q % 6 == 0 and (x % 216 == 0)):
        raise ArithmeticError(
            "Exact check failed: h >= v >= q >= 6 and q % 6 == 0 and (x % 216 == 0)"
        )
    return x // 216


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
    for j, ell, b in ((0, 2, U), (2, 4, 2 * U), (1, 3, U + L)):
        sub.extend(
            [
                ((0, j, ell, -1, 1, 0), b),
                ((1, j + 2, ell + 3, 0, 1, 0), W + b),
                ((1, j + 4, ell + 6, 0, 2, 0), 2 * W + b),
            ]
        )
    return brion(bounds, base, sub)


def brute_population(W, L, V, H, U):
    N = J = 0
    for ell in range(min(L, V, W // 3) + 1):
        for j in range(min(V - ell, (W - 3 * ell) // 2) + 1):
            if j + 2 * ell > U:
                continue
            for i in range(min(V - j - ell, W - 2 * j - 3 * ell) + 1):
                for s in range(V - i - j - ell + 1):
                    t = s + i + j + ell
                    if t <= H:
                        N += H + 1 - t
                        J += t * (H + 1 - t)
    return (N, J)


def brute_local(m, W, L, V, H, U):
    if m <= 0:
        return 0
    answer = 0
    for ell in range(min(L, W // 3, H) + 1):
        for j in range(min((W - 3 * ell) // 2, H - ell) + 1):
            if j + 2 * ell > U:
                continue
            for i in range(min(W - 2 * j - 3 * ell, H - j - ell) + 1):
                for s in range(min(m - 1, H - i - j - ell) + 1):
                    t = s + i + j + ell
                    if V is not None and t > V:
                        continue
                    e = W - i - 2 * j - 3 * ell
                    f = L - ell
                    a = U - j - 2 * ell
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
    prime = 65537
    answer = 0
    for scalar in range(H + 1):
        pivots = {}
        cap = min(V, H - scalar)
        for ell in range(min(L, cap, W // 3) + 1):
            for j in range(min(cap - ell, (W - 3 * ell) // 2) + 1):
                if j + 2 * ell > U:
                    continue
                for i in range(min(cap - j - ell, W - 2 * j - 3 * ell) + 1):
                    for s in range(cap - i - j - ell + 1):
                        terms = {}
                        for x in range(i + 1):
                            for y in range(j + 1):
                                for z in range(ell + 1):
                                    order = s + x + y + z
                                    if order >= m:
                                        continue
                                    v = (s + i - x, x + j - y, y + ell - z, z)
                                    key = (order, *v)
                                    terms[key] = terms.get(key, 0) + comb(i, x) * comb(
                                        j, y
                                    ) * comb(ell, z)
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


class TwoDirections:
    def __init__(self, value):
        self.coefficients = (
            value if isinstance(value, dict) else {(0, 0): Fraction(value)}
        )

    def __add__(self, other):
        if not isinstance(other, TwoDirections):
            other = TwoDirections(other)
        result = self.coefficients.copy()
        for key, value in other.coefficients.items():
            result[key] = result.get(key, 0) + value
        return TwoDirections(result)

    __radd__ = __add__

    def __neg__(self):
        return TwoDirections({key: -value for key, value in self.coefficients.items()})

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, TwoDirections):
            other = TwoDirections(other)
        result = {}
        for (i, j), left in self.coefficients.items():
            for (a, b), right in other.coefficients.items():
                if i + a <= 1 and j + b <= 1:
                    key = (i + a, j + b)
                    result[key] = result.get(key, 0) + left * right
        return TwoDirections(result)

    __rmul__ = __mul__

    def __truediv__(self, denominator):
        return self * Fraction(1, denominator)

    def __pow__(self, exponent):
        result = TwoDirections(1)
        for _ in range(exponent):
            result = result * self
        return result


def interval_volume(h, d, w, u):
    """120 times Euclidean volume; h>d>w, w/2<u<2w/3."""
    h, d, w, u = [
        x if isinstance(x, TwoDirections) else Fraction(x) for x in (h, d, w, u)
    ]
    full = (360 * (2 * h * d - d * d) * w**3 - 330 * h * w**4 + 85 * w**5) / 216
    b = w - 3 * u / 2
    f0 = d * h - d * d / 2 - h * w / 3 + w * w / 18
    return full - (40 * f0 * b**3 - 10 * (h - w / 3) * b**4 + 2 * b**5) / 3


def graph_derivatives(h, d):
    require(h > d > 7, "h > d > 7")
    body = (h - 1, d - 1, 5, 3)
    factor = (h, d, 7, 4)
    separant = (h - 1, d - 1, 4, 2)
    values = [
        TwoDirections({(0, 0): Fraction(x), (1, 0): Fraction(y), (0, 1): Fraction(z)})
        for x, y, z in zip(body, factor, separant)
    ]
    coefficients = interval_volume(*values).coefficients
    return (coefficients[1, 0], coefficients[1, 1])


@cache
def interval_graph(h, d):
    """Regular quadratic, actual index 7 and actual interval degree 4."""
    require(d == 20 and 430 <= h < LOW_START, "d == 20 and 430 <= h < LOW_START")
    require((k + 1) * (h - 1) >= n - A + 1, "(k + 1) * (h - 1) >= n - A + 1")
    first, second = graph_derivatives(h, d)
    raw = (k + 1) ** 4 * (first / 5 + second / 20)
    require(raw > 0, "raw > 0")
    return -(-raw.numerator // raw.denominator)


def total(f, lo, hi, d):
    if lo > hi:
        return 0
    n = hi - lo + 1
    v = [f(j) for j in range(lo, lo + min(d + 1, n))]
    if n <= d + 1:
        return sum(v)
    a = 0
    for i in range(d + 1):
        a += comb(n, i + 1) * v[0]
        v = [y - x for x, y in itertools.pairwise(v)]
    return a


def count(H, V, W, L, U):
    COUNT_CASES.add((H, V, W, L, U))
    V = min(H, V)
    top = min(V, W // 3, L, U // 2)
    if top < 0:
        return 0

    def part(r):
        stop = (top - r) // 2 + 1
        if stop <= 0:
            return 0
        cuts = {0, stop}
        lines = [
            (0, 0),
            (V - r + 1, -2),
            ((W - 3 * r) // 2 + 1, -3),
            (U - 2 * r + 1, -4),
            (W - V - 2 * r + 1, -4),
        ]
        for a, b in lines:
            for c, d in lines:
                if b > d:
                    t = (c - a) // (b - d) + 1
                    if 0 < t < stop:
                        cuts.add(t)

        def F(s):
            x = V - s + 3
            return (
                0 if x < 3 else x * (x - 1) * (x - 2) * (4 * (H + 1 - V) + x - 3) // 24
            )

        def layer(p):
            ell = 2 * p + r
            q = min(V - ell, (W - 3 * ell) // 2, U - 2 * ell) + 1
            a = max(0, W - V - 2 * ell + 1)
            val = F(ell) - F(ell + q)
            if q > a:
                val -= F(W + 2 - 2 * ell - q) - F(W + 2 - 2 * ell - a)
            return val

        cuts = sorted(cuts)
        return sum((total(layer, a, b - 1, 4) for a, b in itertools.pairwise(cuts)))

    return part(0) + part(1)


UNIFORM = [
    ("primary", 75, 88, 6063, 20, 41, []),
    ("early", 141, 166, 9200, 39, 79, trans(2200, 85, 24)),
    ("height", 5000, 5960, 340000, 1390, 2822, trans(1350, 42, 12)[:1]),
    ("middle", 5000, 5770, 1750000, 1460, 2856, trans(1350, 42, 12)[1:]),
    (
        "base",
        12000,
        13800,
        50000000,
        3381,
        6762,
        [
            (4, 4, 10, 8, 2),
            (4, 4, 10, 4, 1, 4 * D // 3),
            (3, 3, 9, 4, 2, 4 * D // 3),
            (3, 3, 9, 8, 3),
            (2, 2, 6, 28, 2),
        ],
    ),
    ("ten", 12000, 13800, 50000000, 3381, 6822, [(4, 4, 10, 8)]),
    (
        "quadratic",
        12000,
        14280,
        50000000,
        3381,
        6762,
        [(3, 3, 8, 19, 2), (3, 3, 7, 24, 2)],
    ),
    ("nine", 12000, 13920, 50000000, 3381, 6822, [(3, 3, 9, 17)]),
    ("eight", 12000, 14040, 50000000, 3381, 6822, [(3, 3, 8, 23)]),
    ("seven", 12000, 14280, 50000000, 3441, 6882, [(3, 3, 7, 27)]),
    ("nine2", 24000, 27840, 100000000, 6762, 13092, [(3, 3, 9, 13, 2)]),
    ("short8", 6000, 7360, 170000, 1730, 3491, [(610, 3, 8, 4), (550, 3, 9, 16)]),
    ("short8d", 6000, 7330, 220000, 1730, 3491, [(547, 3, 8, 21)]),
    ("short7", 6000, 7390, 170000, 1760, 3521, [(620, 3, 7, 4)]),
    ("short6", 6000, 7390, 170000, 1730, 3491, [(665, 2, 6, 4)]),
    ("short6d", 6000, 7360, 200000, 1730, 3461, [(565, 2, 6, 20, 2)]),
]


def minus(x, y):
    return tuple((a - b for a, b in zip(x, y)))


@cache
def price_vector(base, u):
    """Numerators over 4320 of the three individual-chain unit prices."""
    h, d, w = base
    w = max(w, 1)
    d = max(d, w + 3)
    h = max(h, d + 1, (n - A + k) // k)
    require(
        h > d > w + 2 >= 3 and 7 * h < k and (k * h >= n - A + 1),
        "h > d > w + 2 >= 3 and 7 * h < k and (k * h >= n - A + 1)",
    )
    v = tuple((4 * k**3 * mixed5((h, d, w + 2), e, u) for e in UNITS))
    require(min(v) > 0, "min(v) > 0")
    if CONTACT_MODE and w >= 9:
        projected = tuple(4320 * x for x in first_round_projected((h, d, w), u))
        require(
            all(y <= x for x, y in zip(v, projected)),
            "projected vector dominates ordinary vector",
        )
        v = projected
    return v


def pooled_prefix(s, sections, entries=None):
    """Summation by parts with the actual survivor in every tail capacity."""
    entries = [g0, g1, g2][: len(sections)] if entries is None else entries

    def feasible_cap(c):
        h, d, w = c
        d = min(d, h)
        w = min(w, 3 * d)
        return (h, d, w) if w >= 3 else (0, 0, 0)

    capacities = [feasible_cap(minus(g, s)) for g in entries]
    require(
        all((min(c) >= 0 for c in capacities)), "all((min(c) >= 0 for c in capacities))"
    )
    vectors = [price_vector(c, u) for c, u in zip(capacities, sections)]
    numerator = 0
    for j in range(3):
        last = 0
        for c, v in zip(capacities, vectors):
            next_price = max(last, v[j])
            numerator += (next_price - last) * c[j]
            last = next_price
    return ceil(F(numerator, 4320))


def accounting_regressions():
    for prices in itertools.product(range(5), repeat=3):
        for c0 in range(5):
            for c1 in range(c0 + 1):
                for c2 in range(c1 + 1):
                    caps = (c0, c1, c2)
                    bound = 0
                    peak = 0
                    for c, v in zip(caps, prices):
                        q = max(peak, v)
                        bound += (q - peak) * c
                        peak = q
                    actual = max(
                        (
                            prices[0] * x + prices[1] * y + prices[2] * z
                            for z in range(c2 + 1)
                            for y in range(c1 - z + 1)
                            for x in range(c0 - y - z + 1)
                        )
                    )
                    require(actual == bound, "actual == bound")
    print("partial summation: all small capacity and price triples passed", flush=True)


def covers(intervals, lo, hi):
    start = lo
    for a, b in sorted(intervals):
        if a <= start:
            start = max(start, b + 1)
    return start > hi


def finish(caps, *, direct_bound=None, ten_alone=False):
    early = caps["early"]
    middle = tuple((max(caps["height"][j], caps["middle"][j]) for j in range(3)))
    initial = [early, middle]
    exceptional_bill = exceptional(k, A, (g0[0], g0[1], g0[2] + 2))
    if CONTACT_MODE:
        exceptional_bill += mixed(k, A, g2, g2)
        print("leading coefficient zero-locus bill", mixed(k, A, g2, g2), flush=True)
    require(
        7 * g0[0] < k and A - D > 4 * D // 3, "7 * g0[0] < k and A - D > 4 * D // 3"
    )
    require(
        4 * D + 3 * (4 * D // 3) + 2 == 8 * D + 2,
        "4 * D + 3 * (4 * D // 3) + 2 == 8 * D + 2",
    )
    high8 = [caps["base"]]
    high9 = [caps["base"], caps["nine2"]]
    peel_prices = []
    final_signed_prices = []
    for idx, d, V, lo, hi in SIGNED_INTERVALS:
        w, ell, r, q0, W, L, H, i, z = SIGNED_BODIES[idx]
        u = (H, V, W)
        price = mixed(k, A, (r, max(d, w + 3), w), u)
        if w == 8:
            high8.append(u)
            peel_prices.append(price)
        elif w == 9:
            high9.append(u)
            peel_prices.append(price)
        else:
            final_signed_prices.append(price)
    high8 += high9

    def largest(seq):
        return tuple(max(x[j] for x in seq) for j in range(3))

    max8, max9 = (largest(high8), largest(high9))
    print("section envelopes", early, middle, max8, max9, caps["base"], flush=True)
    case_caps = {
        g2: caps["base"],
        (1350, 42, 9): largest([caps["base"], caps["nine2"]]),
        (1350, 42, 8): caps["quadratic"],
    }
    for idx, d, V, lo, hi in SIGNED_INTERVALS:
        w, ell, r, q0, W, L, H, i, z = SIGNED_BODIES[idx]
        if w >= 8:
            product = (r, d, w)
            u = (H, V, W)
            case_caps[product] = largest([case_caps.get(product, u), u])
    preceding = [
        (
            product,
            u,
            mixed(k, A, (product[0], max(product[1], product[2] + 3), product[2]), u),
        )
        for product, u in case_caps.items()
    ]

    @cache
    def prefix(h, d, w):
        s = (h, d, w)
        early_cost = pooled_prefix(s, initial)
        options = [early_cost]
        for product, u, whole in preceding:
            residual = minus(product, s)
            if (
                min(residual) < 0
                or residual[0] == 0
                or residual[1] == 0
                or (residual[2] < 3)
            ):
                continue
            shared = pooled_prefix(s, [*initial, u], [g0, g1, product])
            options.append(min(shared, early_cost + whole))
        return exceptional_bill + max(options)

    pre = exceptional_bill + pooled_prefix((0, 0, 0), initial)
    # At index ten the Ten source in frontier mode handles a singleton
    # linear product, so no other terminal removal accompanies it.
    # Older profiles keep their original envelope.
    def active(name):
        return not ten_alone or name != "ten"

    final_uniform = [
        mixed(k, A, g2, caps[name]) for name, *_ in UNIFORM[4:] if active(name)
    ]
    uniform_peel = max(
        mixed(k, A, g2, caps[name]) for name, *_ in UNIFORM[4:11] if active(name)
    )
    nine_prices = [
        mixed(k, A, (1350, max(d, 12), 9), (H, V, W))
        for idx, d, V, lo, hi in SIGNED_INTERVALS
        for w, ell, r, q0, W, L, H, i, z in [SIGNED_BODIES[idx]]
        if w == 9
    ]
    combined_uniform = pre + max(uniform_peel, *peel_prices) + max(final_uniform)
    if ten_alone:
        ten = next(r for r in UNIFORM if r[0] == "ten")
        require(FRONTIER_MODE and g2[2] == 10 and all(t[2] == 10 for t in ten[-1]),
                "Ten requires the entire residual index and last degree one")
        isolated = pre + mixed(k, A, g2, caps["ten"])
        print("separate Ten total", isolated, "other uniform", combined_uniform, flush=True)
        combined_uniform = max(combined_uniform, isolated)
    combined_signed = pre + mixed(k, A, g2, caps["base"]) + max(final_signed_prices)
    pair = (
        pre
        + max(uniform_peel, *nine_prices)
        + 2 * max((single(k, A, 1350, 42, w, 1) for w in [3, 4]))
    )
    print("cut totals", combined_uniform, combined_signed, "pair", pair, flush=True)
    require(
        max(combined_uniform, combined_signed, pair) <= B,
        "max(combined_uniform, combined_signed, pair) <= B",
    )
    peaks = {}
    examined = 0
    direct_count = 0
    for w in range(3, 11):
        for a in range(1, w // 3 + 1):
            peak = (0,)
            for d in range((w + 2) // 3, 43):
                windows = []
                for name, m, W, H, L, U, corners in UNIFORM[4:]:
                    if name.startswith("short") and (w == 10 or (w >= 8 and a >= 2)):
                        continue
                    for x, y, ww, t, *opts in corners:
                        if FRONTIER_MODE and name == "ten" and a != 1:
                            continue
                        power, eta = opts + [1, A - D][len(opts) :]
                        if w >= ww and a >= power and (d >= y):
                            end = P if eta == A - D else 4 * D + 3 * eta + 2
                            windows.append((t * D, end, x, 1350))
                if a == 2:
                    if w == 8 and d < EIGHT_END:
                        windows.append((max(4 * D + 3, d * D), EIGHT_END * D, 3, 1350))
                    elif w == 9 and d < NINE_END:
                        windows.append((max(8 * D, d * D), NINE_END * D, 3, 1350))
                    elif w == 7:
                        if d <= 20:
                            windows.append(
                                (max(4 * D + 3, d * D), 24 * D, LOW_START, LOW_END)
                            )
                        elif d <= 23:
                            windows.append((d * D, 24 * D, 360, LOW_END))
                windows.sort()
                for h in range(d, 1351):
                    examined += 1
                    start = max(4 * D + 3, d * D)
                    for lo, hi, hl, hr in windows:
                        if hl <= h <= hr and lo <= start:
                            start = max(start, hi + 1)
                    if start > P:
                        continue
                    require(w <= 7 or (w <= 9 and a == 1), (h, d, w, a, start))
                    direct_count += 1
                    price = (
                        interval_graph(h, d)
                        if (w, a, d) == (7, 2, 20) and h >= 430
                        else single(k, A, h, d, w, a)
                    )
                    if direct_bound is not None:
                        price = min(price, direct_bound(k, A, h, d, w, a, price))
                    total = prefix(h, d, w) + price
                    peak = max(peak, (total, h, d, w, a, price))
            peaks[w, a] = peak
            print("direct total peak", w, a, peak, flush=True)
            require(peak[0] <= B, "peak[0] <= B")
    worst = max(
        *[x[0] for x in peaks.values()], combined_uniform, combined_signed, pair
    )
    print("examined shapes", examined, "direct shapes", direct_count, flush=True)
    print("BUDGET", B, "TOTAL", worst, "SPARE", B - worst, flush=True)
    print(
        "PASS agreements",
        A,
        "safe errors",
        n - A,
        "first failure at least",
        n - A + 1,
        flush=True,
    )


SIGNED_BODIES = [
    (8, 3, 1350, 59875, 50000, 11250, 300000000, 1975, 4),
    (8, 3, 1350, 59550, 50000, 11250, 300000000, 1910, 4),
    (8, 3, 1350, 58017, 51612, 11700, 10000000000, 1876, 4),
    (8, 3, 1350, 57300, 49500, 10750, 290000000, 1825, 4),
    (8, 3, 1350, 58783, 52456, 11512, 10000000000, 1858, 4),
    (8, 3, 1350, 115222, 102936, 23550, 20000000000, 3664, 4),
    (8, 3, 1350, 346836, 311208, 70650, 23000000000, 10812, 4),
    (8, 3, 1350, 58001, 52268, 11775, 10000000000, 1772, 4),
    (8, 3, 1350, 59585, 54422, 12467, 10000000000, 1836, 4),
    (8, 3, 1350, 60911, 55502, 12335, 10000000000, 1843, 4),
    (8, 3, 1350, 60182, 55645, 12515, 10000000000, 1747, 4),
    (8, 3, 1350, 57200, 49500, 10750, 290000000, 1800, 5),
    (8, 3, 1350, 59225, 52300, 10950, 300000000, 1845, 5),
    (8, 3, 1350, 58850, 52300, 10950, 300000000, 1770, 5),
    (8, 3, 1350, 60800, 55300, 11350, 300000000, 1800, 5),
    (8, 3, 1350, 60320, 55300, 11350, 300000000, 1720, 5),
    (7, 457, 469, 3093380, 3868100, 922400, 9623000, 13340, 4),
    (7, 454, 620, 691743, 673625, 124225, 14300000000, 20249, 4),
    (7, 470, 500, 1029750, 1282700, 292800, 3193000, 4250, 4),
    (7, 500, 620, 1027300, 1282700, 292800, 3193000, 3900, 4),
    (7, 360, 620, 504251, 490625, 90775, 9600000000, 14893, 4),
    (9, 3, 1350, 45600, 38800, 9120, 160000000, 1400, 0),
    (9, 3, 1350, 45400, 38800, 9120, 160000000, 1350, 0),
]
SIGNED_INTERVAL_CAP = {
    (8, 3, 1350, 59875, 50000, 11250, 300000000, 1975, 4): 23500,
    (8, 3, 1350, 59550, 50000, 11250, 300000000, 1910, 4): 23500,
    (8, 3, 1350, 58017, 51612, 11700, 10000000000, 1876, 4): 23294,
    (8, 3, 1350, 57300, 49500, 10750, 290000000, 1825, 4): 23265,
    (8, 3, 1350, 58783, 52456, 11512, 10000000000, 1858, 4): 23278,
    (8, 3, 1350, 115222, 102936, 23550, 20000000000, 3664, 4): 46370,
    (8, 3, 1350, 346836, 311208, 70650, 23000000000, 10812, 4): 140160,
    (8, 3, 1350, 58001, 52268, 11775, 10000000000, 1772, 4): 23535,
    (8, 3, 1350, 59585, 54422, 12467, 10000000000, 1836, 4): 24520,
    (8, 3, 1350, 60911, 55502, 12335, 10000000000, 1843, 4): 25068,
    (8, 3, 1350, 60182, 55645, 12515, 10000000000, 1747, 4): 24921,
    (8, 3, 1350, 57200, 49500, 10750, 290000000, 1800, 5): 23265,
    (8, 3, 1350, 59225, 52300, 10950, 300000000, 1845, 5): 24581,
    (8, 3, 1350, 58850, 52300, 10950, 300000000, 1770, 5): 24581,
    (8, 3, 1350, 60800, 55300, 11350, 300000000, 1800, 5): 25991,
    (8, 3, 1350, 60320, 55300, 11350, 300000000, 1720, 5): 25991,
    (7, 457, 469, 3093380, 3868100, 922400, 9623000, 13340, 4): 1844607,
    (7, 454, 620, 691743, 673625, 124225, 14300000000, 20249, 4): 300355,
    (7, 470, 500, 1029750, 1282700, 292800, 3193000, 4250, 4): 602869,
    (7, 500, 620, 1027300, 1282700, 292800, 3193000, 3900, 4): 602869,
    (7, 360, 620, 504251, 490625, 90775, 9600000000, 14893, 4): 218005,
    (9, 3, 1350, 45600, 38800, 9120, 160000000, 1400, 0): 38800,
    (9, 3, 1350, 45400, 38800, 9120, 160000000, 1350, 0): 38800,
}
SIGNED_INTERVALS = [
    (0, 3, 179872, 268435455, 1275068397),
    (0, 4, 178185, 268435455, 1275068397),
    (0, 5, 176225, 335544315, 1275068397),
    (0, 6, 174225, 402653178, 1275068397),
    (1, 7, 172048, 469762041, 1275068397),
    (1, 8, 170108, 536870904, 1275068397),
    (2, 9, 163715, 603979767, 1275068397),
    (2, 11, 159918, 738197493, 1275068397),
    (3, 10, 160201, 671088630, 1275068397),
    (4, 12, 160809, 805306356, 1275068397),
    (5, 13, 311646, 872415219, 920887664),
    (6, 13, 941568, 920887664, 1275068397),
    (7, 14, 156018, 939524082, 1275068397),
    (7, 15, 154217, 1006632945, 1275068397),
    (8, 16, 156890, 1073741808, 1172948872),
    (9, 16, 160648, 1107057394, 1275068397),
    (10, 17, 158121, 1140850671, 1275068397),
    (10, 18, 156306, 1207959534, 1275068397),
    (11, 3, 172418, 268435455, 1275068397),
    (11, 4, 170832, 268435455, 1275068397),
    (11, 5, 169010, 335544315, 1275068397),
    (11, 6, 167145, 402653178, 1275068397),
    (11, 7, 165302, 469762041, 1275068397),
    (11, 8, 163489, 536870904, 1275068397),
    (12, 9, 167754, 603979767, 1275068397),
    (12, 10, 165900, 671088630, 1275068397),
    (13, 11, 164018, 738197493, 1275068397),
    (13, 12, 162216, 805306356, 1275068397),
    (13, 13, 160424, 872415219, 1275068397),
    (14, 14, 164409, 939524082, 1275068397),
    (14, 15, 162570, 1006632945, 1275068397),
    (15, 16, 160782, 1073741808, 1275068397),
    (15, 17, 159010, 1140850671, 1275068397),
    (15, 18, 157266, 1207959534, 1275068397),
    (16, 3, 9550557, 268435455, 1377208215),
    (16, 4, 9550833, 268435455, 1377207573),
    (16, 5, 9550473, 335544315, 1377206909),
    (16, 6, 9550349, 402653178, 1377206281),
    (16, 7, 9550371, 469762041, 1377205682),
    (16, 8, 9549876, 536870904, 1377205091),
    (16, 9, 9549591, 603979767, 1377204509),
    (16, 10, 9550111, 671088630, 1377204069),
    (16, 11, 9549796, 738197493, 1377203694),
    (16, 12, 9549194, 805306356, 1377203245),
    (16, 13, 9549558, 872415219, 1377202924),
    (16, 14, 9548931, 939524082, 1377202606),
    (16, 15, 9549187, 1006632945, 1377202361),
    (16, 16, 9549208, 1073741808, 1377202057),
    (16, 17, 9548527, 1140850671, 1377201959),
    (16, 18, 9548014, 1207959534, 1377201637),
    (16, 19, 9548514, 1275068397, 1377201728),
    (16, 20, 9548377, 1342177260, 1377201672),
    (17, 3, 2183552, 858541006, 1610612712),
    (17, 4, 2154892, 892208275, 1610612712),
    (17, 5, 2126527, 925867954, 1610612712),
    (17, 6, 2098616, 959494183, 1610612712),
    (17, 7, 2071238, 993051737, 1610612712),
    (17, 8, 2044140, 1026524125, 1610612712),
    (17, 9, 2017608, 1059850292, 1610612712),
    (17, 10, 1991465, 1092997351, 1610612712),
    (17, 11, 1965863, 1125887323, 1610612712),
    (17, 12, 1940578, 1158474089, 1610612712),
    (17, 13, 1915798, 1190631049, 1610612712),
    (17, 14, 1891412, 1222238300, 1610612712),
    (17, 15, 1867558, 1253073777, 1610612712),
    (17, 16, 1844082, 1282871366, 1610612712),
    (17, 17, 1820920, 1311176159, 1610612712),
    (17, 18, 1798263, 1337143186, 1610612712),
    (17, 19, 1775997, 1359278130, 1610612712),
    (17, 20, 1754267, 1374303908, 1610612712),
    (18, 3, 3179717, 268435455, 1432806569),
    (18, 4, 3179575, 268435455, 1432806157),
    (18, 5, 3179596, 335544315, 1432806052),
    (18, 6, 3179625, 402653178, 1432805931),
    (18, 7, 3179673, 469762041, 1432805771),
    (18, 8, 3179491, 536870904, 1432805441),
    (18, 9, 3179503, 603979767, 1432805353),
    (18, 10, 3179521, 671088630, 1432805258),
    (18, 11, 3179546, 738197493, 1432805144),
    (18, 12, 3179601, 805306356, 1432804970),
    (18, 13, 3179360, 872415219, 1432804756),
    (18, 14, 3179357, 939524082, 1432804702),
    (18, 15, 3179353, 1006632945, 1432804649),
    (18, 16, 3179348, 1073741808, 1432804599),
    (18, 17, 3179342, 1140850671, 1432804553),
    (18, 18, 3179332, 1207959534, 1432804511),
    (18, 19, 3179320, 1275068397, 1432804476),
    (18, 20, 3179302, 1342177260, 1432804451),
    (19, 3, 3175503, 268435455, 1515864965),
    (19, 4, 3175587, 268435455, 1515864491),
    (19, 5, 3175449, 335544315, 1515864155),
    (19, 6, 3175525, 402653178, 1515863712),
    (19, 7, 3175377, 469762041, 1515863415),
    (19, 8, 3175433, 536870904, 1515863053),
    (19, 9, 3175287, 603979767, 1515862741),
    (19, 10, 3175320, 671088630, 1515862470),
    (19, 11, 3175380, 738197493, 1515862094),
    (19, 12, 3175197, 805306356, 1515861925),
    (19, 13, 3175216, 872415219, 1515861709),
    (19, 14, 3175246, 939524082, 1515861450),
    (19, 15, 3175154, 1006632945, 1515861308),
    (19, 16, 3175064, 1073741808, 1515861130),
    (19, 17, 3175061, 1140850671, 1515860999),
    (19, 18, 3175057, 1207959534, 1515860873),
    (19, 19, 3175050, 1275068397, 1515860756),
    (19, 20, 3175040, 1342177260, 1515860651),
    (20, 21, 1260173, 1409286123, 1610612712),
    (20, 22, 1244796, 1476394986, 1610612712),
    (20, 23, 1229800, 1543503849, 1610612712),
    (21, 3, 137633, 536870904, 872415219),
    (21, 4, 136273, 536870904, 872415219),
    (21, 5, 134890, 536870904, 872415219),
    (21, 6, 133492, 536870904, 872415219),
    (21, 7, 132079, 536870904, 872415219),
    (21, 8, 130650, 536870904, 872415219),
    (21, 9, 129286, 603979767, 872415219),
    (21, 10, 127931, 671088630, 872415219),
    (22, 11, 126603, 738197493, 872415219),
    (22, 12, 125294, 805306356, 872415219),
]


def single(k, A, h, d, w, power):
    """Use the extra linear power bound, or the quadratic graph when necessary."""
    if w <= 4 or power == 2:
        require(w <= 7, "w <= 7")
        return graph(k, A, h, d, w)
    require(power == 1 and 5 <= w <= 9, "power == 1 and 5 <= w <= 9")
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
    require(value > 0, "value > 0")
    old = ((k + 1) ** 4 * value + 1079) // 1080
    return min(old, joint_linear_terminal(k, A, h, d)) if JOINT_MODE and w == 8 else old


def polynomial_derivative(source, body, *directions):
    terms = {e: F(c) for c, e in source}
    for v in directions:
        nxt = {}
        for e, c in terms.items():
            for j, x in enumerate(v):
                if e[j] and x:
                    ee = list(e)
                    ee[j] -= 1
                    ee = tuple(ee)
                    nxt[ee] = nxt.get(ee, F(0)) + c * e[j] * x
        terms = nxt
    return sum((c * prod((x**a for x, a in zip(body, e))) for e, c in terms.items()))


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


PLAIN_TERMS = [
    (F(720, 216), (1, 1, 3)),
    (F(-360, 216), (0, 2, 3)),
    (F(-330, 216), (1, 0, 4)),
    (F(85, 216), (0, 0, 5)),
]


def plain_price(k, g, q):
    """The same pyramid theorem after omitting the extra-degree cap."""
    h, d, w = g
    s = (h - 1, d - 1, w - 3)
    L = (h - 1, d - 1, w - 2)
    require(
        all((v[0] >= v[1] >= v[2] >= 0 for v in (g, s, L, q))),
        ("plain nef chamber", g, q),
    )
    require(min(L) > 0 and w >= 5, "plain embedding")
    value = polynomial_derivative(PLAIN_TERMS, L, g, q) / 20
    value += polynomial_derivative(PLAIN_TERMS, L, g, s, q) / 60
    return ceil((k + 1) ** 3 * value)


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


def check_uniform():
    caps = {}
    for name, m, W, H, L, U, corners in UNIFORM:
        V = (m * A - 1) // D
        require(
            H >= V >= m + W and max(H, m * A) < P,
            "H >= V >= m + W and max(H, m * A) < P",
        )
        N, J = population(H, V, W, L, U)
        require(N == count(H, V, W, L, U), "N == count(H, V, W, L, U)")
        surplus = m * A * N - D * J - n * rankj(m, W, L, H, U)
        margins = [surplus]
        for x, y, w, t, *opts in corners:
            a, eta = opts + [1, A - D][len(opts) :]
            require(
                0 < eta <= A - D and t >= max(y, 4),
                "0 < eta <= A - D and t >= max(y, 4)",
            )
            debit = 0
            for j in range(1, 1 + min(H // x, V // y, W // w, L // a, U // (2 * a))):
                v = min(V - j * y, (m * A - 1 - j * t * D - (j - 1) * eta) // D)
                if v < 0:
                    break
                debit += eta * count(H - j * x, v, W - j * w, L - j * a, U - 2 * j * a)
            margins.append(surplus - debit)
        require(min(margins) > 0, (name, margins))
        print(
            "uniform",
            name,
            (m, W, H, L, V, U),
            "floors",
            [v // (m * N) for v in margins],
            flush=True,
        )
        caps[name] = (H, V, W)
    require(caps["primary"] == g0, "caps['primary'] == g0")
    return caps


def signed_coverage():
    """No interpolation between sampled site degrees: union closed intervals."""
    for z in (4, 5):
        for d in range(3, EIGHT_END):
            spans = [
                (lo, hi)
                for idx, dd, V, lo, hi in SIGNED_INTERVALS
                if dd == d
                and SIGNED_BODIES[idx][:3] == (8, 3, 1350)
                and (SIGNED_BODIES[idx][-1] == z)
            ]
            require(covers(spans, max(4 * D + 3, d * D), EIGHT_END * D), (8, z, d))
    for d in range(3, NINE_END):
        spans = [
            (lo, hi)
            for idx, dd, V, lo, hi in SIGNED_INTERVALS
            if dd == d and SIGNED_BODIES[idx][:3] == (9, 3, 1350)
        ]
        require(covers(spans, max(8 * D, d * D), NINE_END * D), (9, d))
    for hl, hr in [(LOW_START, 469), (470, 499), (500, LOW_END)]:
        for d in range(3, 21):
            spans = [
                (lo, hi)
                for idx, dd, V, lo, hi in SIGNED_INTERVALS
                if dd == d
                and SIGNED_BODIES[idx][0] == 7
                and (SIGNED_BODIES[idx][1] <= hl)
                and (SIGNED_BODIES[idx][2] >= hr)
            ]
            require(covers(spans, max(4 * D + 3, d * D), 24 * D), (7, hl, hr, d))
    for d in range(21, 24):
        spans = [
            (lo, hi)
            for idx, dd, V, lo, hi in SIGNED_INTERVALS
            if dd == d
            and SIGNED_BODIES[idx][0] == 7
            and (SIGNED_BODIES[idx][1] <= 360)
            and (SIGNED_BODIES[idx][2] >= LOW_END)
        ]
        require(covers(spans, d * D, 24 * D), (7, "upper", d))
    print("signed closed-interval coverage passed", flush=True)


@cache
def population(H, V, W, L, U):
    POPULATION_CASES.add((H, V, W, L, U))
    value = (
        alternative_population(H, V, W, L, U),
        alternative_population(H, V, W, L, U, True),
    )
    if H >= V >= W >= 0 and min(L, U) >= 0:
        require(
            value == sizes(W, L, V, H, U, W, W), "independent Brion population/moment"
        )
    return value


rankj = compact_rank


def mixed(k, A, g, u):
    h, d, w = g
    body = (h, d, w + 2)
    require(h > d > w + 2 >= 3 and k * h >= n - A + 1, "mixed chamber and persistence")
    require(all(mixed5(body, e, u) > 0 for e in UNITS), "mixed positive directions")
    old = ceil(F(4 * k**3 * mixed5(body, g, u), 4320))
    if w == 8:
        # Every index-eight entry has U3 degree <=2. Its individual
        # missed constituent is priced on its own regular separant graph.
        require((k + 1) * (h - 1) >= n - A + 1, "quadratic section persistence")
        return min(old, plain_price(k, g, u))
    return old


@cache
def local_costs(body):
    w, ell, r, q0, W, L, H, i, z = body
    U = SIGNED_INTERVAL_CAP[body]
    require(i > 0 and q0 > i and H - r >= q0 + W, "signed local chamber")
    rebate = REBATES.get(body, 0)
    gs = range((q0 + rebate + i - 1) // i + 1)
    orders = [q0 - i * g + rebate * (min(2, g // 4) - 1) for g in gs]
    require(0 <= rebate <= i and orders[-1] <= 0, "contact rebate and zero tail")
    ranks = [rankj(q, W, L, H, U) for q in orders]
    result = []
    for h in (ell, r):
        differences = [
            ranks[g] - rankj(orders[g] - g, W - w, L - 2, H - h, U - z) for g in gs
        ]
        require(
            differences[-1] == 0 and min(differences) >= 0,
            "complete local contact range",
        )
        result.append((h, max(differences)))
    return result


def signed_intervals():
    global SIGNED_INTERVALS
    left = (8, 3, 1350, 115222, 102753, 23550, 100000000000, 3709, 4)
    right = (8, 3, 1350, 346836, 311208, 70650, 130000000000, 10812, 4)
    if not CONTACT_MODE:
        SIGNED_BODIES.extend([left, right])
    SIGNED_INTERVAL_CAP[left] = 46293
    SIGNED_INTERVAL_CAP[right] = 140160
    cases = SIGNED_INTERVALS + (
        []
        if CONTACT_MODE
        else [
            (23, 13, 310931, 13 * D, EIGHT_END * D),
            (24, 13, 941568, 13 * D, EIGHT_END * D),
        ]
    )
    out = []
    margins = []
    contacts = 0
    for idx, d, V, oldlo, oldhi in cases:
        body = SIGNED_BODIES[idx]
        w, ell, r, q0, W, L, H, i, z = body
        U = SIGNED_INTERVAL_CAP[body]
        require(
            H - r >= V and max(H, q0 * A) < P,
            "signed global chamber and characteristic",
        )
        rebate = REBATES.get(body, 0)
        N, J = population(H, V, W, L, U)
        lo, hi = oldlo, oldhi
        if CONTACT_MODE:
            lo = max(d * D, 8 * D if w == 9 else 4 * D + 3)
            hi = (NINE_END if w == 9 else EIGHT_END if w == 8 else 24) * D
        checks = []
        for h, loss in local_costs(body):
            Np, Jp = population(H - h, V - d, W - w, L - 2, U - z)
            size = N - Np
            require(size > 0, "positive quotient dimension")
            slope = Np - i * size
            constant = (
                size * ((q0 - i) * A + (i + rebate) * D) - D * (J - Jp) - n * loss
            )
            checks.append((size, slope, constant))
            if slope > 0:
                lo = max(lo, (-constant) // slope + 1)
            elif slope < 0:
                hi = min(hi, (constant - 1) // (-slope))
            elif constant <= 0:
                hi = lo - 1
        hi = min(hi, ((q0 - i) * A + (i + rebate) * D - 1) // i)
        if lo <= hi:
            require(d * D <= lo, "degree lower bound")
            for size, slope, constant in checks:
                for delta in (lo, hi):
                    value = constant + slope * delta
                    require(value > 0, ("signed endpoint", idx, d, delta))
                    margins.append(F(value, (q0 - i) * size))
            out.append((idx, d, V, lo, hi))
            if idx in (5, 6, 23, 24):
                print("join interval", idx, d, V, lo, hi, flush=True)
    for body in SIGNED_BODIES:
        contacts += 2 * ((body[3] + REBATES.get(body, 0) + body[7] - 1) // body[7] + 1)
    SIGNED_INTERVALS = out
    print(
        "signed intervals",
        len(out),
        "height/contact checks",
        contacts,
        "minimum normalized margin",
        min(margins),
        flush=True,
    )
    signed_coverage()


def controls():
    from random import Random

    rng = Random(81173)
    for _ in range(120):
        H, V, W, L, U = (
            rng.randrange(18),
            rng.randrange(16),
            rng.randrange(15),
            rng.randrange(6),
            rng.randrange(13),
        )
        expected = brute_population(W, L, V, H, U)
        require(expected == population(H, V, W, L, U), "raw population/moment")
        require(expected[0] == count(H, V, W, L, U), "second population count")
    for _ in range(45):
        W = rng.randrange(3, 15)
        L = rng.randrange(W // 3 + 1)
        U = rng.randrange(W + 1)
        m = rng.randrange(1, 15)
        H = W + m + rng.randrange(8)
        require(
            rankj(m, W, L, H, U) == brute_local(m, W, L, None, H, U),
            "raw local gain census",
        )
    for m, W, L, V, H, U in [
        (3, 4, 1, 6, 8, 2),
        (4, 5, 1, 6, 8, 3),
        (3, 6, 2, 6, 7, 4),
    ]:
        require(
            brute_local(m, W, L, V, H, U) == direct_local(m, W, L, V, H, U),
            "independent substitution rank",
        )
    accounting_regressions()
    projection_controls()
    contact_tail_negative_control()
    for h in (430, 443, 456):
        ell = (h - 1, 19, 5, 3)
        g = (h, 20, 7, 4)
        s = (h - 1, 19, 4, 2)
        a, b = graph_derivatives(h, 20)
        for residue in range(6):
            first = []
            second = []
            for m in range(8 + residue, 8 + residue + 42, 6):
                v = tuple(m * x for x in ell)
                f = count(*v[:3], v[2], v[3]) - count(
                    *minus(v, g)[:3], minus(v, g)[2], minus(v, g)[3]
                )
                # L>=W is redundant. No last-exponent cap in direct graph.
                vv = minus(v, s)
                vg = minus(vv, g)
                t = f - count(*vv[:3], vv[2], vv[3]) + count(*vg[:3], vg[2], vg[3])
                first.append(f)
                second.append(t)
            for values, order, expected in [(first, 4, a / 5), (second, 3, b / 20)]:
                for _ in range(order):
                    values = [y - x for x, y in pairwise(values)]
                require(
                    all(F(x, 6**order) == expected for x in values),
                    "direct graph lattice regression",
                )
    require(
        plain_price(k, (1350, 13, 8), (23000000000, 941568, 311208))
        == 22223421981012633109313431434885584000,
        "proper section baseline",
    )
    require(B == 154095187621958656428822154526901524485, "production budget")
    print(
        "controls: 120 raw populations, 45 local counts, 3 matrix ranks, 36 graph coefficients passed",
        flush=True,
    )


def contact_tail_negative_control():
    """A too-short scan falsely accepts replacing the separant budget."""
    body = SIGNED_BODIES[5]
    w, _, _, q0, W, L, H, i, z = body
    U = SIGNED_INTERVAL_CAP[body]
    h, d, V, agreement = 13, 13, 311646, 213700000
    delta = 13 * D
    N, J = population(H, V, W, L, U)
    Np, Jp = population(H - h, V - d, W - w, L - 2, U - z)
    E = N - Np
    cutoff = (q0 - i) * agreement + 2 * i * D - i * delta
    margins = []
    for g in range(9):
        order = q0 - i * g + i * (min(2, g // 4) - 1)
        loss = rankj(order, W, L, H, U) - rankj(order - g, W - w, L - 2, H - h, U - z)
        margins.append(
            F(E * cutoff + Np * delta - D * (J - Jp) - n * loss, (q0 - i) * E)
        )
    require(
        min(margins[:8]) > 0 and margins[8] < 0,
        "negative control must reject truncated contact range",
    )
    print(
        "negative control: contacts 0..7 falsely pass; contact eight rejects",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--profile",
        choices=["sections", "contact", "frontier", "joint", "graded"],
        default="sections",
    )
    parser.add_argument("--only", choices=["all", "controls", "signed"], default="all")
    parser.add_argument("--agreement", type=int)
    args = parser.parse_args()
    defaults = {
        "sections": A,
        "contact": 213696000,
        "frontier": 213660000,
        "joint": 213650000,
        "graded": 213630000,
    }
    global_agreement = (
        args.agreement if args.agreement is not None else defaults[args.profile]
    )
    require(k < global_agreement <= n, "agreement range")
    globals()["A"] = global_agreement
    if args.profile == "contact":
        configure_contact()
    elif args.profile == "frontier":
        configure_frontier()
    elif args.profile == "joint":
        configure_joint()
    elif args.profile == "graded":
        configure_graded()
    if args.only in ("all", "controls"):
        controls()
    if args.only == "controls":
        return
    signed_intervals()
    if args.only == "signed":
        return
    caps = check_uniform()
    finish(caps)
    for caps in COUNT_CASES:
        require(
            count(*caps) == alternative_population(*caps), "independent strip count"
        )
    print(
        "independent populations",
        len(POPULATION_CASES),
        "strip/graph counts",
        len(COUNT_CASES),
        flush=True,
    )


def sum_vec(*args):
    return tuple((sum(t) for t in zip(*args, strict=True)))


@cache
def projected_reference(body, aux):
    """Project the two derivative products. Each entry prices one factor grade."""
    jet = (1, 1, 3)
    shift = (0, 0, 1)
    rho = sum_vec(jet, shift)
    G = sum_vec(body, shift)
    E = minus(G, jet)
    L = minus(E, jet)
    base = minus(G, rho)
    for h, d, w in (
        aux,
        G,
        E,
        base,
        L,
        minus(E, rho),
        minus(L, rho),
        minus(sum_vec(E, E, E), rho),
        minus(sum_vec(E, E), L),
    ):
        require(h >= d >= w >= 0, "projection chamber")
    require(7 * body[0] < k and k * E[0] >= n - A + 1, "projection persistence")

    def one(v):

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
            + C(base, minus(E, rho), sum_vec(E, E, G)) / 4
            + C(base, minus(E, rho), minus(L, rho)) / 6
        )
        require(q > 0, "positive projected price")
        return q * (k + 4) ** 3 / 4320

    return tuple((one(v) for v in UNITS))


def configure_contact():
    global CONTACT_MODE, g0, LOW_START
    CONTACT_MODE = True
    LOW_START = 459
    heights = {"primary": 6160, "early": 9271, "ten": 55456031, "nine2": 178972108}
    if A < 213700000:
        LOW_START = 460
        heights = {
            "primary": 6210,
            "early": 9340,
            "ten": 100000000,
            "quadratic": 60000000,
            "seven": 70000000,
            "nine2": 600000000,
        }
    for j, row in enumerate(UNIFORM):
        name, m, W, H, L, U, corners = row
        UNIFORM[j] = (name, m, W, heights.get(name, H), L, U, corners)
    g0 = (heights["primary"], (75 * A - 1) // D, 88)
    for idx, body in enumerate(SIGNED_BODIES):
        if idx == 16:
            old = body
            body = (body[0], LOW_START, *body[2:])
            SIGNED_BODIES[idx] = body
            SIGNED_INTERVAL_CAP[body] = SIGNED_INTERVAL_CAP[old]
        REBATES[body] = body[7] // 20 if body[0] >= 8 else 0


# Exact cubic expansion of projected_reference, numerator denominator 3.
# The controls certify the identity on a full four-by-four-by-four grid
# and an independent auxiliary basis. Each coordinate has degree <=3.
PROJECTED_CUBICS = [
    [
        [],
        [(-130680, 0, 0, 0), (139860, 0, 0, 1), (-50760, 0, 0, 2), (6300, 0, 0, 3)],
        [
            (81900, 0, 0, 0),
            (-142470, 0, 0, 1),
            (72000, 0, 0, 2),
            (-11550, 0, 0, 3),
            (139860, 0, 1, 0),
            (-101520, 0, 1, 1),
            (18900, 0, 1, 2),
        ],
    ],
    [
        [(-130680, 0, 0, 0), (139860, 0, 0, 1), (-50760, 0, 0, 2), (6300, 0, 0, 3)],
        [(130680, 0, 0, 0), (-139860, 0, 0, 1), (50760, 0, 0, 2), (-6300, 0, 0, 3)],
        [
            (-139860, 0, 1, 0),
            (101520, 0, 1, 1),
            (-18900, 0, 1, 2),
            (139860, 1, 0, 0),
            (-101520, 1, 0, 1),
            (18900, 1, 0, 2),
        ],
    ],
    [
        [
            (81900, 0, 0, 0),
            (-142470, 0, 0, 1),
            (72000, 0, 0, 2),
            (-11550, 0, 0, 3),
            (139860, 0, 1, 0),
            (-101520, 0, 1, 1),
            (18900, 0, 1, 2),
        ],
        [
            (-139860, 0, 1, 0),
            (101520, 0, 1, 1),
            (-18900, 0, 1, 2),
            (139860, 1, 0, 0),
            (-101520, 1, 0, 1),
            (18900, 1, 0, 2),
        ],
        [
            (-83190, 0, 0, 0),
            (144735, 0, 0, 1),
            (-81240, 0, 0, 2),
            (14875, 0, 0, 3),
            (50760, 0, 2, 0),
            (-18900, 0, 2, 1),
            (-142470, 1, 0, 0),
            (144000, 1, 0, 1),
            (-34650, 1, 0, 2),
            (-101520, 1, 1, 0),
            (37800, 1, 1, 1),
        ],
    ],
]


@cache
def first_round_projected(body, aux):
    h, d, w = body
    require(h >= d >= w >= 9, "projected cubic chamber")
    require(aux[0] >= aux[1] >= aux[2] >= 0, "projected auxiliary chamber")
    require(7 * h < k and k * (h - 1) >= n - A + 1, "projected persistence")
    powers = [[x**j for j in range(4)] for x in body]
    values = []
    for row in PROJECTED_CUBICS:
        value = sum(
            u
            * sum(
                c * powers[0][a] * powers[1][b] * powers[2][z] for c, a, b, z in terms
            )
            for u, terms in zip(aux, row)
        )
        require(value > 0, "positive projected unit price")
        values.append(F(value * (k + 4) ** 3, 3 * 4320))
    return tuple(values)


def projection_controls():
    checks = 0
    for h, d, w in product(range(100, 104), range(30, 34), range(12, 16)):
        for aux in [(3, 2, 1), (4, 3, 1), (4, 2, 1)]:
            require(
                first_round_projected((h, d, w), aux)
                == projected_reference((h, d, w), aux),
                "cubic polynomial identity on determining grid",
            )
            checks += 3
    print("projected cubic identities: determining grid checks", checks, flush=True)


def configure_frontier():
    """Literal full certificate with three single-factor excess windows."""
    global CONTACT_MODE, FRONTIER_MODE, LOW_START, LOW_END, EIGHT_END, NINE_END, g0
    CONTACT_MODE = True
    FRONTIER_MODE = True
    LOW_START = 459
    LOW_END = 632
    EIGHT_END = 20
    NINE_END = 14
    g0 = (5100, (80 * A - 1) // D, 94)
    UNIFORM[0] = ("primary", 80, 94, 5100, 22, 44, [])
    UNIFORM[1] = ("early", 141, 167, 9879, 40, 80, UNIFORM[1][-1])
    replacement_corners = {
        "ten": [(4, 4, 10, 8, 1, 5 * D // 3), (4, 4, 10, 9, 1, 2 * D), (4, 4, 10, 10)],
        "quadratic": [(3, 3, 8, 20, 2), (3, 3, 7, 24, 2)],
        "nine": [(3, 3, 9, 18)],
        "eight": [(3, 3, 8, 24)],
        "seven": [(3, 3, 7, 28)],
        "nine2": [(3, 3, 9, 14, 2)],
        "short8": [(615, 3, 8, 4), (549, 3, 9, 16)],
        "short8d": [(527, 3, 8, 21)],
        "short7": [(632, 3, 7, 4)],
    }
    for idx, row in enumerate(UNIFORM):
        if row[0] in replacement_corners:
            UNIFORM[idx] = (*row[:-1], replacement_corners[row[0]])
    for idx in (17, 19, 20):
        old = SIGNED_BODIES[idx]
        new = (*old[:2], LOW_END, *old[3:])
        SIGNED_BODIES[idx] = new
        SIGNED_INTERVAL_CAP[new] = SIGNED_INTERVAL_CAP[old]
    old = SIGNED_BODIES[16]
    new = (old[0], LOW_START, *old[2:])
    SIGNED_BODIES[16] = new
    SIGNED_INTERVAL_CAP[new] = SIGNED_INTERVAL_CAP[old]
    for body in SIGNED_BODIES:
        REBATES[body] = (
            body[7] // 3 if body[0] == 9 else body[7] // 20 if body[0] == 8 else 0
        )
    joins = (7, LOW_START, LOW_END, 691743, 673474, 137580, 14300000000, 20047, 4)
    upper = (7, 360, LOW_END, 504251, 500486, 98292, 9600000000, 14745, 4)
    SIGNED_BODIES.extend([joins, upper])
    SIGNED_INTERVAL_CAP[joins] = 287080
    REBATES[joins] = 200
    SIGNED_INTERVAL_CAP[upper] = 213667
    REBATES[upper] = 147
    SIGNED_INTERVALS.extend(
        [
            (23, 19, 1776000, 19 * D, 24 * D),
            (23, 20, 1761627, 20 * D, 24 * D),
            (24, 21, 1260173, 21 * D, 24 * D),
            (10, 19, 154500, 19 * D, 20 * D),
            (15, 19, 155600, 19 * D, 20 * D),
            (22, 13, 123900, 13 * D, 14 * D),
        ]
    )


def joint_linear_terminal(k, A, h, d):
    """All three actual combined-degree classes for linear index eight."""
    b = max(d - 1, 7)
    a = max(h - 1, b + 1, (n - A + k) // k)
    require(a > b >= 7 and k * a >= n - A + 1, "joint terminal chamber")
    cross = b * h + a * d - b * d
    numerators = (
        9457 - 4392 * a - 600 * b * b - 677 * h + 1200 * a * b + 232 * cross,
        22680 - 11104 * a - 1488 * b * b - 2000 * h + 2976 * a * b + 704 * cross,
        29024 - 14528 * a - 1920 * b * b - 2784 * h + 3840 * a * b + 992 * cross,
    )
    require(min(numerators) > 0, "positive simultaneous-cap terminal fees")
    return ((k + 2) ** 4 * max(numerators) + 7) // 8


def configure_joint():
    global JOINT_MODE, LOW_END, g0
    configure_frontier()
    JOINT_MODE = True
    LOW_END = 635
    heights = {"primary": 5160, "nine2": 200000000}
    for idx, row in enumerate(UNIFORM):
        name, m, W, H, L, U, corners = row
        if name == "short8d":
            corners = [(531, 3, 8, 21)]
        if name == "short7":
            corners = [(635, 3, 7, 4)]
        UNIFORM[idx] = (name, m, W, heights.get(name, H), L, U, corners)
    g0 = (5160, (80 * A - 1) // D, 94)
    for idx in (17, 19, 20, 23, 24):
        old = SIGNED_BODIES[idx]
        new = (*old[:2], LOW_END, *old[3:])
        SIGNED_BODIES[idx] = new
        SIGNED_INTERVAL_CAP[new] = SIGNED_INTERVAL_CAP[old]
        REBATES[new] = REBATES[old]
    SIGNED_INTERVALS.append((23, 18, 1800000, 18 * D, 24 * D))
    lower_join = (7, LOW_START, LOW_END, 691743, 670784, 144595, 14300000000, 21214, 4)
    SIGNED_BODIES.append(lower_join)
    SIGNED_INTERVAL_CAP[lower_join] = 286220
    REBATES[lower_join] = 1499
    SIGNED_INTERVALS.extend(
        (25, d, V, d * D, 24 * D)
        for d, V in [(18, 1780000), (19, 1750000), (20, 1731865)]
    )


def configure_graded():
    """Use actual jet degree to tailor the final uniform removal strips."""
    global LOW_END, NINE_END, g0
    configure_joint()
    LOW_END = 642
    NINE_END = 15
    heights = {
        "primary": 5300,
        "middle": 2000000,
        "quadratic": 100000000,
        "nine2": 100000000,
    }
    for idx, row in enumerate(UNIFORM):
        name, m, W, H, L, U, corners = row
        if name == "early":
            m, W, H, L, U = 144, 171, 9775, 41, 82
        if name == "nine2":
            corners = [(3, 3, 9, 15, 2)]
        if name == "short8":
            corners = [
                (621, 3, 8, 4),
                (560, 3, 9, 16),
                (551, 16, 9, 16),
                (546, 17, 9, 17),
            ]
        if name == "short8d":
            corners = [(538, 21, 8, 21), (530, 22, 8, 22), (522, 23, 8, 23)]
        if name == "short7":
            corners = [(642, 3, 7, 4)]
        UNIFORM[idx] = (name, m, W, heights.get(name, H), L, U, corners)
    g0 = (5300, (80 * A - 1) // D, 94)
    for idx in (17, 19, 20, 23, 24, 25):
        old = SIGNED_BODIES[idx]
        new = (*old[:2], LOW_END, *old[3:])
        SIGNED_BODIES[idx] = new
        SIGNED_INTERVAL_CAP[new] = SIGNED_INTERVAL_CAP[old]
        REBATES[new] = REBATES[old]
    SIGNED_INTERVALS.append((22, 14, 122500, 14 * D, 15 * D))


if __name__ == "__main__":
    main()
