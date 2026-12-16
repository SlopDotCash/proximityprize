"""Exact flag, Jacobian and cutoff checks for moving-secants.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil, comb

if __package__:
    from .kernel_slicing import BLS
    from .moving_conormals import N, verify_inclusion
else:
    from kernel_slicing import BLS
    from moving_conormals import N, verify_inclusion


def disjoint_probabilities():
    """Equal sums for two disjoint i-subsets of Z/32, for i up to 14."""
    rows = [[0] * 32 for _ in range(15)]
    rows[0][0] = 1
    for x in range(32):
        for i in range(14, 0, -1):
            for z in range(32):
                rows[i][z] += rows[i - 1][(z - x) % 32]
    counts = []
    result = []
    for i, row in enumerate(rows):
        assert sum(row) == comb(32, i)
        equal = sum(a * a for a in row)
        count = equal - sum(v * comb(32 - 2 * j, i - j) for j, v in enumerate(counts))
        counts.append(count)
        result.append(F(count, comb(32, i) * comb(32 - i, i)))
        assert 0 <= result[-1] <= 1
    assert result[:2] == [1, 0]
    return result


def half_flags():
    c = F(17, 31) + F(1, 10000)
    probabilities = disjoint_probabilities()
    # At b=2, only sums with a unique complete pair contribute.
    unique = 0
    for fixed in (0, 2):
        pairs = (32 - fixed) // 2
        unique += (
            16
            * pairs
            * sum(
                comb(fixed, i) * comb(pairs - 1, 14 - i) * 2 ** (14 - i)
                for i in range(fixed + 1)
            )
        )
    loss = (1 - c) * F(unique, comb(32, 16) * comb(16, 2))
    for b in range(3, 18):
        size = b + 14
        count = comb(size, b)
        var_total = var_root = F()
        for i in range(min(14, b) + 1):
            weight = F(comb(14, i) * comb(b, i), count) * (32 * probabilities[i] - 1)
            var_total += weight
            var_root += weight * (F(b - i, size) - 2 * c * F(b, size) + c * c)
        assert min(var_total, var_root) >= 0 and c > F(b, size)
        excess = size * var_root / (4 * (c - F(b, size)))
        cap = comb(size - 1, b - 2) // (b - 1)
        gap = c - F(32 * cap, count)
        if gap > 0:
            excess = min(excess, c * c * var_total / (4 * gap))
        loss += excess
    odd = F(sum(comb(16, i) * comb(15, 17 - i) for i in range(1, 18, 2)), comb(31, 17))
    flags = c + loss, c + loss / odd
    assert [ceil(u * 10**12) for u in flags] == [555010869622, 561534325862]
    return flags


def jacobian(q, d, nodes):
    """One phase-one example per row, over the BLS scalar field."""
    p = BLS
    zeta = pow(7, (p - 1) // q, p)
    assert pow(zeta, q // 2, p) == p - 1
    exponents = list(range(1, d + 1))
    exponents.append((1 - sum(exponents)) % q)
    assert len(set(exponents)) == d + 1 and 0 not in exponents
    assert sum(exponents) % q == 1
    poles = [pow(zeta, i, p) for i in exponents]
    rank = nodes * (d + 1)
    rows = []
    for y in range(2, nodes + 2):
        # f(z) = 1/L(y(1+z)). The node row is y times the y derivative.
        den = [1]
        for b in poles:
            den = [
                ((y - b) * a + y * c) % p
                for a, c in zip(den + [0], [0] + den, strict=True)
            ]
        f = [pow(den[0], -1, p)]
        for j in range(1, rank + 1):
            f.append(
                -f[0] * sum(den[i] * f[j - i] for i in range(1, min(j, d + 1) + 1)) % p
            )
        rows.extend([0] * i + f[: rank - i] for i in range(d))
        rows.append([((i + 1) * f[i + 1] + i * f[i]) % p for i in range(rank)])
    assert len(rows) == rank
    for i in range(rank):
        pivot = next(j for j in range(i, rank) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inv = pow(rows[i][i], -1, p)
        for row in rows[i + 1 :]:
            scale = row[i] * inv % p
            if scale:
                for j in range(i, rank):
                    row[j] = (row[j] - scale * rows[i][j]) % p
    print("phase-one exponents", exponents, "BLS rank", rank)


def check(q, d, nodes, target, u, expected):
    h = N // q
    degree = d * h - 1
    hits = degree + 2 * h
    r = nodes * (d + 1)
    assert q * h == N == 2**30 and q & (q - 1) == 0
    assert d % 2 == 0 and 4 <= d <= r < degree < target < hits < N
    assert 4 * r < N
    repeats = ceil(F(d * (d + 1), q - 1))
    branches = repeats**nodes if repeats >= 2 else 2 ** (nodes // 2)
    assert 0 < u < 1
    slope = (nodes + 1 + F(1, branches)) * h + r
    assert nodes * h > slope * (1 - u)
    a = 1 + (nodes - 1) * u - (1 - u) / branches
    cutoff = a * hits * (degree - r) // (a * (degree - r) + nodes * u * (2 * h + r))
    assert target <= cutoff == expected < hits

    def excludes(limit):
        ell = F(hits - limit, 2 * h + r)
        v = F(limit, degree - r)
        normal = (ell - u * v) / (1 - u)
        return ell > 0 and nodes * normal >= (nodes - 1 + F(1, branches)) * ell

    assert excludes(target) and excludes(cutoff) and not excludes(cutoff + 1)
    print("rate", F(d, q), "order", r, "branches", branches, "cutoff", cutoff)
    if d == 16:
        tails = []
        for s, m in ((524200000, 1790800000000000), (529000000, 1829200000000000)):
            assert r < s < degree
            tails.append((cutoff - target) * m // (cutoff - degree + s) + 1)
        print("tail degrees", tails)
        return tails


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    some, explicit = half_flags()
    jacobian(32, 16, 3)
    assert check(32, 16, 3, 549453955, some, 549738713) == [949497669570, 961266441146]
    assert check(32, 16, 3, 549453955, explicit, 549465825) == [
        39599473553,
        40090117981,
    ]
    for q, nodes, target, cutoff in (
        (32, 10, 278921216, 279412135),
        (64, 14, 142606336, 142784326),
        (128, 31, 71303168, 71350026),
    ):
        verify_inclusion(q)
        jacobian(q, 8, nodes)
        check(q, 8, nodes, target, F(9, q - 1), cutoff)


if __name__ == "__main__":
    verify()
