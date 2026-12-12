#!/usr/bin/env python3
"""Exact interpolation and recovery checks for mca-weighted-jets.md.

Count the translated monomials by total degree and derivative index.
This does not enumerate grid coordinates or check the geometric arguments.
"""

from fractions import Fraction
from math import comb, factorial


def ranks(s, mu, width, v):
    """Return (source width, local rank at mu, local rank at 2 mu) by degree."""
    limit = 2 * mu + width
    # C_0(t,l) is 1 for all positive l.
    count = [[0] + [1] * limit for _ in range(v + 1)]
    for j in range(1, s + 1):
        for t in range(1, v + 1):
            for ell in range(j + 1, limit + 1):
                count[t][ell] += count[t - 1][ell - j]

    def local(row, t, u):
        return sum(
            min(
                row[width + 1] - row[max(0, -h)],
                row[u - t - h] - row[max(0, -t - h)],
            )
            for h in range(-width, u - t)
        )

    for t, row in enumerate(count):
        yield row[width + 1], local(row, t, mu), local(row, t, 2 * mu)


def check(n, hits, degree, pairs, s, mu, width, v, height, expected, max_n):
    assert v <= height and v * degree < mu * hits
    assert s <= width and v < n // 3 - 1
    assert 2 * (n // 4) <= hits
    surplus = []
    for t, (count, single, double) in enumerate(ranks(s, mu, width, v)):
        assert double >= 2 * single
        surplus.append(
            count * (mu * hits - degree * t)
            - (n - 2 * pairs) * single
            - pairs * double
        )
    total = sum(surplus)
    tilted = sum((height + 1 - t) * x for t, x in enumerate(surplus))
    assert total > 0 and tilted > 0
    assert (total, tilted) == expected
    if n == 1024:
        # Transition from degree 254 to 255 earns two further hits.
        assert 2 * mu > v
    ell = Fraction((s + 1) * v * (width + 1) ** s, factorial(s))
    embedding = (s + 2) * height * ell
    recovery = Fraction(4, 3) * max_n**s * (2**29 * ell + max_n * embedding)
    upper = 2**30 + 16 * (max_n + (s + 2) * height + recovery)
    assert upper < 2**126
    print(n, total, tilted, "upper bound rounded down", int(upper))


def transpositions(n, j, adapted):
    dim = j * (j + 2)
    bonus = j * comb(j + 1, 2) + comb(j, 2) if adapted else 0
    if adapted:
        assert 4 * bonus <= (dim - 1) * dim
    return int(
        Fraction(n, j + 2) + Fraction(dim - 1, 2) + 1 - Fraction(bonus, dim)
    )


def main():
    assert transpositions(1024, 9, True) == 138
    for e in range(11, 19):
        assert transpositions(2**e, 11, False) <= 229 * 2**(e - 11)
    check(1024, 524, 254, 138, 5, 156, 186, 309, 16384,
          (215677835878, 293347539310866), 1024)
    check(2048, 1048, 512, 229, 3, 110, 90, 218, 8192,
          (602813294, 1426910615187), 2**18)


if __name__ == "__main__":
    main()
