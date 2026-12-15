"""Exact checks for the two-row law, Walsh variance and the square-field obstruction.

The first part enumerates every sign vector on a prescribed support. The
second tests the subfield identities using the norm in a quadratic extension.
Only the finite identities are tested here. The probability bounds as the
field size grows require the separate arguments in the research notes.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations
from math import comb


def legendre(x, p):
    a = pow(x % p, (p - 1) // 2, p)
    return -1 if a == p - 1 else a


def law(t, agree):
    """Numbers of patterns at each pair of completed scores."""
    out = Counter()
    for i in range(agree + 1):
        for j in range(t - agree + 1):
            a, b = 2 * i - agree, 2 * j - (t - agree)
            out[a + b, a - b] += comb(agree, i) * comb(t - agree, j)
    return out


def check_support(p, support):
    """A 1 bit represents a negative sign, including in the random multiplier."""
    t = len(support)
    assert len(set(support)) == t
    size = 1 << t
    patterns = range(size)
    rows = [
        sum((legendre(x - j, p) == -1) << k for k, j in enumerate(support))
        for x in range(p)
    ]
    score = [t - 2 * e.bit_count() for e in patterns]
    for x, y in combinations(range(p), 2):
        observed = Counter((score[e ^ rows[x]], score[e ^ rows[y]]) for e in patterns)
        assert observed == law(t, t - (rows[x] ^ rows[y]).bit_count())

    def parity(x):
        return 1 - 2 * (x.bit_count() % 2)

    correlations = [sum(parity(s & row) for row in rows) for s in patterns]
    for cut in range(t + 1):
        selected = [e for e in patterns if score[e] >= cut]
        counts = [sum(score[e ^ row] >= cut for row in rows) for e in patterns]
        assert sum(counts) == p * len(selected)
        # Scale the variance by 2^(2t) so both sides are integers.
        variance = size * sum(x**2 for x in counts) - sum(counts) ** 2
        walsh = [sum(parity(s & e) for e in selected) for s in patterns]
        assert variance == sum(
            (walsh[s] * correlations[s]) ** 2 for s in range(1, size)
        )
        for e, completed in enumerate(counts):
            actual = completed
            for k, j in enumerate(support):
                w = score[e ^ rows[j]]
                correction = 1 - 2 * ((e >> k) & 1)
                actual += (w - correction >= cut) - (w >= cut)
            assert 0 <= actual <= p and abs(actual - completed) <= t
    print(
        f"p={p}, t={t}, {size} sign vectors, {comb(p, 2)} pair laws, {t + 1} thresholds"
    )


def check_subfield(ell):
    """Realize F_(ell^2) as pairs, with u^2 a fixed nonsquare."""
    d = next(x for x in range(2, ell) if legendre(x, ell) == -1)
    field = [(a, b) for a in range(ell) for b in range(ell)]
    inside = [(a, 0) for a in range(ell)]
    outside = [(a, b) for a, b in field if b]

    def kernel(x, y):
        return legendre((x[0] - y[0]) ** 2 - d * (x[1] - y[1]) ** 2, ell)

    for x in field:
        total = sum(kernel(x, y) for y in inside)
        assert total == (ell - 1 if x[1] == 0 else -1)
        assert sum(kernel(x, y) for y in outside) == -total
    for x, z in combinations(inside, 2):
        assert sum(kernel(x, j) * kernel(z, j) for j in outside) == 1 - ell
    # With any subset of the subfield the selected subfield rows off
    # the poles have the exact same score, independently of their labels.
    for labels in combinations(inside, min(5, ell - 1)):
        assert all(kernel(x, j) == 1 for x in inside if x not in labels for j in labels)
    print(f"Q={ell**2}, subfield size {ell}, off-subfield row sum -1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_support(13, [1, 2, 6, 7, 9])
    check_support(17, [0, 1, 2, 4, 8, 16])
    check_support(19, [2, 4, 6, 7, 8, 11, 14])
    check_support(29, [0, 2, 4, 5, 11, 16, 17, 23])
    for prime in (5, 7, 11, 13, 17):
        check_subfield(prime)
