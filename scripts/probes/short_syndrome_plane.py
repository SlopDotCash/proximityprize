"""Integer and rational certificates for short-syndrome-plane.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from math import comb

N = 2**30
HALF = 375368748
# For m = 8,...,28 the four multipliers (b,c,a,g) in thousandths.
DUAL = [
    (-127778, 29630, 4630, 92593),
    (-165467, 29667, 9467, 73333),
    (-205460, 31609, 14092, 71839),
    (-285664, 41124, 16407, 110153),
    (-359451, 46488, 20992, 124521),
    (-437249, 50594, 27391, 132541),
    (-499602, 51992, 35187, 126834),
    (-637179, 64103, 38667, 192308),
    (-750200, 70112, 45300, 210337),
    (-883405, 76365, 53833, 229885),
    (-980359, 78204, 64531, 224066),
    (-1207979, 93390, 68920, 304533),
    (-1426222, 104409, 77149, 355845),
    (-1575087, 107625, 89921, 355064),
    (-1710460, 110388, 102876, 365007),
    (-2106719, 133597, 106257, 513834),
    (-2347826, 141304, 118696, 543478),
    (-2468958, 140417, 134325, 510417),
    (-2986111, 166667, 139333, 694444),
    (-3316241, 177465, 151977, 750440),
    (-3532277, 179577, 169803, 733568),
]


def excess(m, missing, limit):
    """Slack in the upper bound on coincident missing triples."""
    a, c = divmod(missing, N)
    return limit * comb(m, 3) - N * comb(a, 3) - c * comb(a, 2)


def plane_cap(e, m):
    """Bound the union of all collision classes, then test the remaining maps."""
    k = N // 2 - 1
    s = N - k - e
    h, t = e - s, N - e

    def bound(z):
        denom = F(t * t, N - z) + F(z, m - 1) - k
        assert denom > 0
        return (s + F(h, m - 1)) / denom

    if m <= 7:
        assert m * (e - 2 * s) < e
        return int(m * bound(s))

    slack = excess(m, m * (N - h), k)
    assert slack >= 0
    a = m * (N - h) // N
    deficit = F(slack, comb(a, 2))
    classes = int(m * bound(h) + (bound(s) - bound(h)) * deficit / (h - s))
    b, c, a, g = (F(x, 1000) for x in DUAL[m - 8])
    assert min(c, a, g) > 0

    def margin(count):
        assert count > 0
        squares = F(
            m * (m * h - 2 * e) * (count - 1) + m * (m - 1) * e, count * (m - 1) ** 2
        )

        def local(j):
            slope = b + c * min(j, m - 1)
            p = max(0, min(1, slope / (2 * g)))
            return comb(j, 3) - a * j - slope * p + g * p * p

        return (
            N * min(map(local, range(m + 1)))
            + b * e
            + a * m * (N - h)
            + 2 * c * s * m
            - g * squares
            - k * comb(m, 3)
        )

    assert classes <= 250 and margin(251 - classes) > 0
    return classes


def basic(rate, e, m):
    k = N // rate - 1
    s = N - k - e
    t = N - e
    assert 4 * e < 3 * (N - k) and (m - 1) * (e - 2 * s) < e and 2 * s * t >= k * e

    def balanced(size, total):
        a, c = divmod(total, size)
        return size * comb(a, 3) + c * comb(a, 2)

    gap = balanced(e, 2 * s * m) + balanced(t, k * m) - k * comb(m, 3)
    assert gap > 0 and t * t > k * (N - s)
    return gap, m * ((N - s) * s // (t * t - k * (N - s)))


def partitions(sizes=()):
    if sum(sizes) == 8:
        yield sizes
        return
    for i, v in enumerate(sizes):
        yield from partitions((*sizes[:i], v + 1, *sizes[i + 1 :]))
    yield from partitions((*sizes, 1))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    p = 3 * 2**128 + 25 * 2**68 + 1
    assert pow(3, (p - 1) // 2, p) == p - 1 and 2**136 > p and p // 2**128 == 3
    assert (p - 1) % 2**68 == 0 and pow(pow(3, (p - 1) // 8, p), 4, p) == p - 1
    hist = Counter((len(s) - 1, sum(x >= 2 for x in s)) for s in partitions())
    assert sum(hist.values()) == 4140 and hist[3, 4] == 105
    assert max(v for _, v in hist) == 4 and max(v for d, v in hist if d == 1) == 2
    print("octagon prime, lines, maximizers", p, hist[1, 1] + hist[1, 2], hist[3, 4])
    for rate, e, m in (
        (2, 371277611, 10),
        (4, 575218834, 6),
        (8, 697932186, 4),
        (16, 754974720, 4),
    ):
        print("basic denominator, errors, excess, cap", rate, e, *basic(rate, e, m))
    k = N // 2 - 1
    h = 2 * HALF - N + k
    assert 4 * HALF < 3 * (N - k) and 0 < N - k - HALF < h < k
    assert excess(29, 29 * (N - h), k) < 0
    sizes = [plane_cap(HALF, m) for m in range(2, 29)]
    assert max(sizes) <= 250
    print("half errors, largest class union bound, terminal cap", HALF, max(sizes), 250)


if __name__ == "__main__":
    verify()
