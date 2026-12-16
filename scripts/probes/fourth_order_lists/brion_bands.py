"""Sum the positive Taylor bands using only Python integer and rational arithmetic.

See docs/research/proximity-gap/brion-bands.md. Run with m W V c for a single
support or without arguments for verification against taylor_compression.layer.
"""

import sys
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

n = 6
I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def dot(a, b):
    return sum(map(int.__mul__, a, b))


@cache
def inverse(rows):
    # Fraction-free Gauss-Jordan, returns |det| and |det| times inverse.
    a = [list(x + y) for x, y in zip(rows, I)]
    prev = 1
    for k in range(n):
        h = next(i for i in range(k, n) if a[i][k])
        a[k], a[h] = a[h], a[k]
        row = a[k]
        p = row[k]
        for i in range(n):
            if k != i:
                q = a[i][k]
                a[i] = [(p * x - q * y) // prev for x, y in zip(a[i], row)]
        prev = p
    sign = 1 if prev > 0 else -1
    D = abs(prev)
    B = tuple(tuple(sign * x for x in row[n:]) for row in a)
    assert D and all(
        dot(row, col) == D * (i == j)
        for i, row in enumerate(rows)
        for j, col in enumerate(zip(*B))
    )
    return D, B


def vertices(A, b, vs, h):
    """Clip a simple polytope by row h. Each vertex is its tuple of active rows."""

    def inside(v):
        D, B = inverse(tuple(A[i] for i in v))
        coeff = [dot(A[h], col) for col in zip(*B)]
        slack = D * b[h] - sum(b[i] * x for i, x in zip(v, coeff))
        if slack:
            return slack > 0
        # Perturb each bound by epsilon^(i+1) in increasing index order.
        return next((x for x in coeff if x), -1) < 0

    keep = {v for v in vs if inside(v)}
    if len(keep) == len(vs) or not keep:
        return keep

    def ridges(s):
        return {v[:j] + v[j + 1 :] for v in s for j in range(n)}

    return keep | {v + (h,) for v in ridges(keep) & ridges(vs - keep)}


def formula(m, W, V, c, *, tilts=()):
    """Yield the signed tangent cones of the full polytope minus its high weights."""
    if W < 1 or min(m, V, c) < 0:
        raise ValueError("Require W >= 1 and m,V,c >= 0")
    # M,y,r,a,j,x. Each pair (row,bound) represents row dot point <= bound.
    bounds = [(1, W), (1, W), (0, c), (0, W), (0, W), (0, W)]
    constraints = []
    for e, (lo, h) in zip(I, bounds):
        constraints.extend([(tuple(-v for v in e), -lo), (e, h)])
    constraints.extend(
        [
            ((-1, 1, 0, 0, 0, 0), V - m),
            ((1, -1, 0, 0, 0, 1), m),
            ((1, 0, 1, 0, 0, 0), W),
            ((1, 0, 2, 1, 0, 0), W + c),
            ((0, 0, 1, 1, 1, -1), 0),
            ((1, 0, 1, 2, 3, -4), 0),
            ((1, 0, 1, 1, 2, -3), c),
        ]
    )
    # U=W-2r-a-max(0,a+r+M-W)
    for g in (0, 1):
        constraints.extend(
            [
                ((g, 0, 3 + g, 2 + g, 1, 1), (1 + g) * W),
                ((1 + 2 * g, 0, 5 + 2 * g, 3 + 2 * g, 2, 1), (2 + 2 * g) * W + c),
                ((1 + 3 * g, 0, 7 + 3 * g, 5 + 3 * g, 3, 2), (3 + 3 * g) * W),
            ]
        )
    # Clip both polytopes before subtracting the high weights. Here
    # t = m + y - M, so alpha*t + beta*x <= cap is linear in cone coordinates.
    for alpha, beta, cap in tilts:
        constraints.append(((-alpha, alpha, 0, 0, 0, beta), cap - alpha * m))
    # weight >= y iff x+z-y >= ell
    constraints.extend(
        [
            ((0, 1, -3, -2, -1, -1), 0),
            ((1, 4, -15, -10, -5, -4), 0),
            ((1, 3, -11, -8, -4, -3), c),
        ]
    )
    A, b = zip(*constraints)
    vs = set(product(*(range(i, i + 2) for i in range(0, 2 * n, 2))))
    for h in range(2 * n, len(A)):
        vs = vertices(A, b, vs, h)
        if h == len(A) - 4:
            full = vs
    for v in full ^ vs:
        R = tuple(A[i] for i in v)
        yield (1 if v in full else -1), R, tuple(b[i] for i in v)


# exp(p*t) with exponential generating coefficients, truncated after t^6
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
        sum(comb(i, j) * f[j] * g[i - j] for j in range(i + 1)) for i in range(n + 1)
    )


def shiftadd(out, src, col, p, h, D):
    delta = tuple(h * t for t in col)
    for u, f in src.items():
        v = tuple((x + y) % D for x, y in zip(u, delta))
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


# IMPORTANT common linear functional across all vertices.
@cache
def table(R, k):
    """Numerators by residue, with the regular factors of the denominators absorbed."""
    D, B = inverse(R)
    vals = tuple(dot(col, tuple(k**i for i in range(n))) for col in zip(*B))
    if not all(vals):
        raise ValueError("The specialization is orthogonal to a cone ray")
    terms = {(0,) * n: (1, 0, 0, 0, 0, 0, 0)}
    td = (1, 0, 0, 0, 0, 0, 0)
    den = 720
    for col, p in zip(zip(*B), vals):
        d = D // gcd(D, *col)
        terms = geometric(terms, col, -p, d, D)
        q = d * p
        # Exponential coefficients of 210*q*t/(1-exp(-q*t)).
        td = mul(td, (210, 105 * q, 35 * q * q, 0, -7 * q**4, 0, 5 * q**6))
        den *= 210 * q
    assert len(terms) == D
    return vals, {u: mul(f, td) for u, f in terms.items()}, den


def H(m, W, V, c, *, k=100_000_000, tilts=()):
    """Evaluation contribution summed over positive M,y at t=m+y-M in [0,V]."""
    ans = Fraction()
    for sign, R, b in formula(m, W, V, c, tilts=tilts):
        D, B = inverse(R)
        u = tuple(dot(row, b) % D for row in B)
        vals, terms, den = table(R, k)
        ans += Fraction(sign * shift(terms[u], dot(vals, b))[6], den)
    assert ans.denominator == 1 and ans >= 0
    return int(ans)


total = H


def verify():
    """Check seeded small supports and a large support at two specializations."""
    from random import Random

    if __package__:
        from .taylor_compression import layer
    else:
        from taylor_compression import layer
    if not __debug__:
        raise RuntimeError("Run checks with assertions enabled")
    rng = Random(111)
    cases = [
        (0, 1, 0, 0),
        (1, 1, 0, 1),
        (15, 7, 0, 1),
        (10, 16, 20, 0),
        (4, 8, 6, 2),
        (1, 19, 57, 19),
    ]
    for _ in range(40):
        W = rng.randint(1, 30)
        cases.append(
            (
                rng.randint(1, 2 * W),
                W,
                rng.randint(1, 3 * W),
                rng.randint(0, W // 3 + 1),
            )
        )
    for p in cases:
        expected = sum(layer(*p, M) for M in range(1, p[1] + 1))
        actual = H(*p)
        assert actual == expected, (p, actual, expected)
    p = (8000, 10600, 24758, 1248)
    assert H(*p) == H(*p, k=1024) == 414990790548503978898
    print(f"Passed {len(cases)} layer comparisons and two production specializations")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify()
    elif len(sys.argv) == 5:
        try:
            values = list(map(int, sys.argv[1:]))
        except ValueError:
            raise SystemExit("Usage: brion_bands.py [m W V c]")
        if values[0] < 0 or values[1] < 1 or values[2] < 0 or values[3] < 0:
            raise SystemExit("Usage: brion_bands.py [m W V c]")
        print(H(*values))
    else:
        raise SystemExit("Usage: brion_bands.py [m W V c]")
