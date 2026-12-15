"""Exact controls for trajectory-obstruction.md. No list threshold is tested."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations
from math import comb, prod


def times_linear(poly, a):
    """Multiply a coefficient list by X-a in increasing order."""
    return [b - a * c for b, c in zip([0, *poly], [*poly, 0], strict=True)]


def determinant(rows):
    a = [list(map(Fraction, row)) for row in rows]
    det = 1
    for i, row in enumerate(a):
        pivot = row[i]
        assert pivot
        det *= pivot
        for other in a[i + 1 :]:
            ratio = other[i] / pivot
            for j in range(i, len(row)):
                other[j] -= ratio * row[j]
    return det


def jet(poly, x, order):
    return [
        sum(c * comb(i, j) * x ** (i - j) for i, c in enumerate(poly) if i >= j)
        for j in range(order + 1)
    ]


def family(k, s):
    """Construct every subset solution and test the Newton equation and tail."""

    def poly(skip=None):
        coeffs = [1]
        for a in range(k):
            if a != skip:
                coeffs = times_linear(coeffs, a)
        return coeffs

    # The centre is outside the chosen roots.
    centre = k + 1
    P = jet(poly(), centre, s)
    quotients = [poly(a) for a in range(k)]
    seen = set()
    for poles in combinations(range(k), s):
        f = tuple(map(sum, zip(*(quotients[a] for a in poles), strict=True)))
        seen.add(f)
        g = jet(f, centre, s)
        for i in range(s + 1):
            g[i] = Fraction(g[i] - sum(P[j] * g[i - j] for j in range(1, i + 1)), P[0])
        z = [Fraction(1, centre - a) for a in poles]
        powers = [(-1) ** i * y for i, y in enumerate(g)]
        assert powers == [sum(t**j for t in z) for j in range(1, s + 2)]
        elementary = [Fraction(1)]
        for i in range(1, s + 2):
            elementary.append(
                sum((-1) ** j * powers[j] * elementary[i - 1 - j] for j in range(i)) / i
            )
        assert elementary[-1] == 0
        # Compute Taylor coefficients of (P/(X-a))/(X-a) by series division.
        columns = []
        for a, t in zip(poles, z, strict=True):
            variation = jet(quotients[a], centre, k + s - 1)
            for j in range(len(variation)):
                variation[j] = t * (variation[j] - (variation[j - 1] if j else 0))
            derivative = prod(a - b for b in range(k) if a != b)
            assert variation[k:] == [
                (-1) ** j * derivative * t ** (j + 1) for j in range(k, k + s)
            ]
            columns.append(variation[k:])
        assert determinant(columns)
    assert len(seen) == comb(k, s)
    return len(seen)


def rising(a, r):
    return prod(a + i for i in range(r))


def hankel(m):
    """Compare rational elimination with the two evaluation bases."""
    h = [Fraction(rising(Fraction(3, 2), i), rising(1, i)) for i in range(2 * m + 1)]
    matrix = [[h[i + j] for j in range(m + 1)] for i in range(m + 1)]
    predicted = (-1) ** comb(m + 1, 2) * prod(
        h[i] * rising(-i, i) * rising(Fraction(-1, 2), m - i) / rising(i + 1, m)
        for i in range(m + 1)
    )
    assert determinant(matrix) == predicted != 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = sum(family(9, s) for s in range(1, 6))
    for m in range(14):
        hankel(m)
    k = 2**27
    assert comb(k, 4) == 13521605797971545398582863462400
    print("subset examples", count, "Hankel sizes", 14)
    print("order four", comb(k, 4), "minimum extra degree", (k - 3 + 4) // 5)
