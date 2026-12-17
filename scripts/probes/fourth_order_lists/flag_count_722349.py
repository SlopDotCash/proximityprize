"""Standalone exact count for the revised weighted-flag comparison.

Python standard library only. The cone routines and triangular-rank polytope
formulas are adapted from this checkout's brion_bands.py and triangular_count.py;
all mathematical checks use explicit exceptions, including under python -O.
No external code or data are loaded. See combined-722349.md.
"""

import argparse
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd, ceil

n = 6
IDENTITY = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(a, b):
    return sum(map(int.__mul__, a, b))


@cache
def inverse(rows):
    a = [list(x + y) for x, y in zip(rows, IDENTITY)]
    prev = 1
    for k in range(n):
        h = next((i for i in range(k, n) if a[i][k]))
        a[k], a[h] = (a[h], a[k])
        row = a[k]
        p = row[k]
        for i in range(n):
            if k != i:
                q = a[i][k]
                a[i] = [(p * x - q * y) // prev for x, y in zip(a[i], row)]
        prev = p
    sign = 1 if prev > 0 else -1
    D = abs(prev)
    B = tuple((tuple((sign * x for x in row[n:])) for row in a))
    require(
        D
        and all(
            (
                dot(row, col) == D * (i == j)
                for i, row in enumerate(rows)
                for j, col in enumerate(zip(*B))
            )
        ),
        "exact count invariant",
    )
    return (D, B)


def vertices(A, b, vs, h):
    """Clip a simple polytope by row h. Each vertex is its tuple of active rows."""

    def inside(v):
        D, B = inverse(tuple((A[i] for i in v)))
        coeff = [dot(A[h], col) for col in zip(*B)]
        slack = D * b[h] - sum((b[i] * x for i, x in zip(v, coeff)))
        if slack:
            return slack > 0
        return next((x for x in coeff if x), -1) < 0

    keep = {v for v in vs if inside(v)}
    if len(keep) == len(vs) or not keep:
        return keep

    def ridges(s):
        return {v[:j] + v[j + 1 :] for v in s for j in range(n)}

    return keep | {v + (h,) for v in ridges(keep) & ridges(vs - keep)}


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
            for i in range(n + 1)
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
    vals = tuple((dot(col, tuple((k**i for i in range(n)))) for col in zip(*B)))
    if not all(vals):
        raise ValueError("The specialization is orthogonal to a cone ray")
    terms = {(0,) * n: (1, 0, 0, 0, 0, 0, 0)}
    td = (1, 0, 0, 0, 0, 0, 0)
    den = 720
    for col, p in zip(zip(*B), vals):
        d = D // gcd(D, *col)
        terms = geometric(terms, col, -p, d, D)
        q = d * p
        td = mul(td, (210, 105 * q, 35 * q * q, 0, -7 * q**4, 0, 5 * q**6))
        den *= 210 * q
    require(len(terms) == D, "exact count invariant")
    return (vals, {u: mul(f, td) for u, f in terms.items()}, den)


class LinearForm(tuple):
    def __new__(cls, arg):
        if isinstance(arg, int):
            arg = (0,) * 6 + (arg,)
        return super().__new__(cls, arg)

    def __add__(self, z):
        return LinearForm((x + y for x, y in zip(self, LinearForm(z))))

    __radd__ = __add__

    def __mul__(self, z):
        return LinearForm((x * z for x in self))

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, z):
        return self + -z

    def __rsub__(self, z):
        return z + -self


def count(bounds, eqs, k=101):
    constraints = []
    for e, (lo, hi) in zip(IDENTITY, bounds):
        if hi < lo:
            return 0
        constraints.extend([(tuple((-v for v in e)), -lo), (e, hi)])
    for z in eqs:
        constraints.append((z[:6], -z[6]))
    A, b = zip(*constraints)
    vs = set(product(*(range(i, i + 2) for i in range(0, 12, 2))))
    for h in range(12, len(A)):
        vs = vertices(A, b, vs, h)
    ans = Fraction()
    for v in vs:
        R = tuple((A[j] for j in v))
        rhs = tuple((b[j] for j in v))
        D, B = inverse(R)
        rem = tuple((dot(row, rhs) % D for row in B))
        vals, terms, den = table(R, k)
        ans += Fraction(shift(terms[rem], dot(vals, rhs))[6], den)
    require(ans.denominator == 1 and ans >= 0, "exact count invariant")
    return int(ans)


def rank(m, W, V, c, tilts=(), k=101):
    b, i, j, a, r, u = (LinearForm(e + (0,)) for e in IDENTITY)
    x = i + j + a + r
    t = x + b
    p = i + 2 * j + 3 * a + 4 * r
    C = c - r
    z = W - p
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, m)]
    base = count(
        box,
        [t - V, -z, b + u - m] + [al * t + be * x - limit for al, be, limit in tilts],
        k,
    )
    savings = []
    for high in (True, False):
        for eta in range(4 if high else 3):
            delta = 4 * u - eta if high else 3 * u + C - eta
            cuts = [u - C if high else C + 1 - u, u - b, b + delta - m, t - V, -z]
            cuts.extend((al * t + be * (x + u) - limit for al, be, limit in tilts))
            g = delta - i - j - z
            cuts.extend([g - a, g - C])
            for h in (z - u, z - u - g):
                cuts.extend([-h, delta - i - u - 3 * h, delta - i - u - C - 2 * h])
            savings.append(count(box, cuts, k))
    return (base, savings, base - sum(savings))


def phi288(E, G, d, w, a, b):
    return G * G * (12 * G * (d * b + a * w) + (36 * E - 25 * G) * w * b)


def moments(W, V, c, H, k):
    b, i, j, a, r, u = (LinearForm(e + (0,)) for e in IDENTITY)
    x = i + j + a + r
    t = b + x
    p = i + 2 * j + 3 * a + 4 * r
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, max(V, W, 1))]
    cuts = [t - V, p - W, 3 * t + 2 * x - H]
    return tuple(count(box, cuts + [u - y], k) for y in (1, t, p))


def direct(m, W, V, c, H):
    out = 0
    Z = P = Q = 0
    for b, i, j, a, r in product(
        range(V + 1), range(W + 1), range(W // 2 + 1), range(W // 3 + 1), range(c + 1)
    ):
        x = i + j + a + r
        t = b + x
        p = i + 2 * j + 3 * a + 4 * r
        if t > V or p > W or 3 * t + 2 * x > H:
            continue
        Z += 1
        P += t
        Q += p
        best = 0
        for delta in range(1, 4 * b + 1):
            u = max((delta + 3) // 4, (delta - (c - r) + 2) // 3)
            v = max(0, (delta - i - u + 2) // 3, (delta - i - u - (c - r) + 1) // 2)
            g = max(0, delta - i - j - (W - p))
            if (
                u <= b
                and 3 * t + 2 * (x + u) <= H
                and g <= min(a, c - r)
                and u + v + g <= W - p
            ):
                best = delta
        out += max(0, m - b - best)
    return Z, P, Q, out


def check_small():
    tests = [
        (m, W, V, c, H)
        for W in (3, 4, 5)
        for V in (2, 4)
        for c in (0, 1)
        for m in (2, 4)
        for H in (3 * V, 5 * V)
    ]
    for m, W, V, c, H in tests:
        calculated = (*moments(W, V, c, H, 101), rank(m, W, V, c, ((3, 2, H),), 101)[2])
        require(calculated == direct(m, W, V, c, H), ("small count", m, W, V, c, H))
    print(
        "PASS independent enumeration of",
        len(tests),
        "small weighted flags",
        flush=True,
    )


def comparison(spec, A, d, w, g, a, b, k):
    D = 2**29 - 1
    N = 2**30
    gamma = A - D + 4
    m, W, V, c, H = spec
    Z, P, U = moments(W, V, c, H, k)
    R = rank(m, W, V, c, ((3, 2, H),), k)[2]
    S = m * A * Z - D * P + U - N * R
    y, i, j, s, r, shift_index = (LinearForm(e + (0,)) for e in IDENTITY)
    x = i + j + s + r
    t = y + x
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, min(V // d, W // w, c))]
    cuts = [
        t + d * shift_index - V,
        i + 2 * j + 3 * s + 4 * r + w * shift_index - W,
        r + shift_index - c,
        3 * t + 2 * x + g * shift_index - H,
        b * t + (b * d + a) * shift_index - b * (m * A + W + gamma) // D,
    ]
    M = count(box, cuts, k)
    require(a * D <= b * gamma and M > 0, "height and positive mass")
    charge = ceil(
        Fraction(8, 3) * (D + 81) ** 3 * Fraction(phi288(d, w + 1, d, w, V, W), 288)
    )
    return Z, P, U, R, S, M, charge, (S + M - 1) // M - gamma


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    check_small()
    A = 722349000
    sp = (26000000, 19248400, 34971700, 3600500, 122377500)
    v = comparison(sp, A, 28, 11, 93, 19, 55, 101)
    require(
        v == comparison(sp, A, 28, 11, 93, 19, 55, 100003), "two cone specializations"
    )
    Z, P, U, R, S, M, charge, margin = v
    m, W, V, c, H = sp
    active_degree = min(V, (H + 2 * (m - 1)) // 5)
    width_margin = m * A - (2**29 - 1) * active_degree - m
    require(width_margin >= 0, "finite coefficient saturation")
    print(
        "PASS finite-height saturation: active degree, excess width",
        active_degree,
        width_margin,
    )
    require(S == 303901795820047929688722107003695225628221829975, "surplus")
    require(M == 1638403104819956339658435611309266833429, "shifted mass")
    require(charge == 58371222312133416806634654957253427200, "cofactor charge")
    require(
        margin == 8492 and charge < 146759943553630590310599705471681762236,
        "strict comparison",
    )
    print("PASS new source (Z,degree sum,weight sum,local rank):", Z, P, U, R)
    print("PASS surplus,mass,charge,margin:", S, M, charge, margin)
    print(
        "This certifies a numerical local comparison; see the full replay for the list floor."
    )


if __name__ == "__main__":
    main()
