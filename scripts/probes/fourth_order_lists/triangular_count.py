"""Exact local Taylor rank via promotion slices. No band polynomial evaluation.
Use the generic rational cone arithmetic in brion_bands.
"""

import argparse
from fractions import Fraction
from itertools import product

if __package__:
    from .brion_bands import I, dot, inverse, shift, table, vertices
else:
    from brion_bands import I, dot, inverse, shift, table, vertices


class LinearForm(tuple):
    def __new__(cls, arg):
        if isinstance(arg, int):
            arg = (0,) * 6 + (arg,)
        return super().__new__(cls, arg)

    def __add__(self, z):
        return LinearForm(x + y for x, y in zip(self, LinearForm(z)))

    __radd__ = __add__

    def __mul__(self, z):
        return LinearForm(x * z for x in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, z):
        return self + -z

    def __rsub__(self, z):
        return z + -self


def count(bounds, eqs, k=101):
    constraints = []
    for e, (lo, hi) in zip(I, bounds):
        if hi < lo:
            return 0
        constraints.extend([(tuple(-v for v in e), -lo), (e, hi)])
    for z in eqs:
        constraints.append((z[:6], -z[6]))
    A, b = zip(*constraints)
    vs = set(product(*(range(i, i + 2) for i in range(0, 12, 2))))
    for h in range(12, len(A)):
        vs = vertices(A, b, vs, h)
    ans = Fraction()
    for v in vs:
        R = tuple(A[j] for j in v)
        rhs = tuple(b[j] for j in v)
        D, B = inverse(R)
        rem = tuple(dot(row, rhs) % D for row in B)
        vals, terms, den = table(R, k)
        ans += Fraction(shift(terms[rem], dot(vals, rhs))[6], den)
    assert ans.denominator == 1 and ans >= 0
    return int(ans)


def rank(m, W, V, c, tilts=(), k=101):
    # Baseline: the sixth coordinate runs over 1..m-b.
    b, i, j, a, r, u = (LinearForm(e + (0,)) for e in I)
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
            # u minimal with delta <= 3u+min(u,C)
            delta = 4 * u - eta if high else 3 * u + C - eta
            cuts = [u - C if high else C + 1 - u, u - b, b + delta - m, t - V, -z]
            cuts.extend(al * t + be * (x + u) - limit for al, be, limit in tilts)
            g = delta - i - j - z
            cuts.extend([g - a, g - C])
            # v minimal with delta-i-u <= 2v+min(v,C).
            for h in (z - u, z - u - g):
                cuts.extend([-h, delta - i - u - 3 * h, delta - i - u - C - 2 * h])
            savings.append(count(box, cuts, k))
    return base, savings, base - sum(savings)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for params, expect in [
        ((2352, 2799, 5399, 442), 119480839240258405),
        ((11035, 13030, 25693, 1827, [(0, 1, 11596)]), 1205437222594648124449),
        ((66000, 78200, 153670, 10700, [(0, 1, 69598)]), 55444334717023964715525698),
    ]:
        got = rank(*params)
        print(params, got, flush=True)
        assert got[2] == expect
