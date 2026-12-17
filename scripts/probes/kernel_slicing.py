"""Exact flag and degree bounds in kernel-slicing.md, with both discounted profiles."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: kernel_slicing.py")

from fractions import Fraction as F
from math import comb

if __package__:
    from .discounted_jets import discounted, dn
else:
    from discounted_jets import discounted, dn

Q = 64
N = 2**30
H = N // Q
D = N // 2 - 1
A = 549453955
B = D + 2 * H
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def phases(start):
    """Subset populations by cardinality and sum in Z/64, omitting exponents below start."""
    rows = [[0] * Q for _ in range(34)]
    rows[0][0] = 1
    for x in range(start, Q):
        for j in range(min(33, x - start + 1), 0, -1):
            rows[j] = [v + rows[j - 1][(s - x) % Q] for s, v in enumerate(rows[j])]
    assert all(sum(row) == comb(Q - start, i) for i, row in enumerate(rows))
    return rows


def collisions():
    """Equal sums for ordered disjoint i-sets, removing intersections exactly."""
    counts = []
    prob = []
    for i, row in enumerate(phases(0)[:31]):
        equal = sum(x * x for x in row)
        disjoint = equal - sum(t * comb(Q - 2 * j, i - j) for j, t in enumerate(counts))
        counts.append(disjoint)
        prob.append(F(disjoint, comb(Q, i) * comb(Q - i, i)))
        assert 0 <= prob[-1] <= 1
    assert prob[:2] == [1, 0]
    return prob


def excess(b, c, prob):
    size = b + 30
    gap = c - F(b, size)
    assert gap > 0
    second = (
        sum(
            F(comb(b, i) * comb(30, i), comb(size, b))
            * prob[i]
            * (F(b - i, size) - 2 * c * F(b, size) + c * c)
            for i in range(min(b, 30) + 1)
        )
        / Q
    )
    variance = second - (gap / Q) ** 2
    assert variance >= 0
    return size * Q**2 * variance / (4 * gap)


def unique_pair():
    """Count a 32-set together with its sole distinct pair of a specified sum."""
    count = 0
    for fixed in (0, 2):
        pairs = (Q - fixed) // 2
        count += (
            Q
            // 2
            * pairs
            * sum(
                comb(fixed, i) * comb(pairs - 1, 30 - i) * 2 ** (30 - i)
                for i in range(fixed + 1)
            )
        )
    return F(count, comb(Q, 32) * comb(32, 2))


def cutoffs(u, expected):
    def normal(r):
        return (F(B - A, B - D + r) - u * F(A, D - r)) / (1 - u)

    last = ((B - A) * D - u * A * (B - D)) // (B - A + u * A)
    assert normal(last) > 0 > normal(last + 1)
    limit = B * (D - 32) // (D - 32 + u * (B - D + 32))
    assert A < limit < B
    tails = []
    for s, m in ((524200000, 1790800000000000), (529000000, 1829200000000000)):
        t = (limit - A) * m // (limit - D + s) + 1
        assert 0 < t < m and 32 < s < D
        tails.append(t)
    assert (limit, last, *tails) == expected
    print(
        "multiplier, cutoff, last order, minimum tail degrees", u, limit, last, *tails
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for the finite checks")
    assert (BLS - 1) % N == 0 and BLS // 2**128 > 2**59
    assert H - 1 < D - 32 and 32 * H < A <= 33 * H - 1 and B == 570425343
    assert F(A - D, N) >= F(3, 256) and dn(F(24)) ** 2 > 10**20
    discounted(524200000, "18.05", "0.142", 29287000)
    discounted(529000000, "18.53", "0.238", 28935000)

    populations = phases(1)[33]
    assert min(populations) > 0
    lists = [comb(63, 32) - 32 * t for t in populations]
    assert 0 < min(lists) <= max(lists) < 2**59
    assert lists[1] == 485923067523901635
    prob = collisions()
    c = F(33, 63) + F(1, 10**7)
    loss = sum(excess(b, c, prob) for b in range(3, 34)) + (1 - c) * unique_pair()
    odd = F(sum(populations[1::2]), sum(populations))
    assert c + loss < F("0.53564") and c + loss / odd < F("0.5475")
    print("flag bound in trillionths, rounded up", -(-(c + loss) * 10**12 // 1))
    print("phase 1 list inside V", lists[1])
    cutoffs(F("0.53564"), (551947501, 4388275, 8280430227465, 8383368126903))
    cutoffs(F("0.5475"), (551551907, 3619920, 6971877779116, 7058502737146))


if __name__ == "__main__":
    verify()
