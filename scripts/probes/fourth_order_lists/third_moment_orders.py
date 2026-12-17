"""Exact interpolation and proper cut checks for third-moment-orders.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: third_moment_orders.py")


from fractions import Fraction
from math import ceil

N = 2**30
K = N // 4
D = K - 1
AGREEMENTS = (474300000, 474345000)


def slice_count(q, offset):
    """Sum admissible i counts, split where the two upper bounds cross."""
    size = min(q, (2 * q + offset) // 4) + 1
    split = q // 2 + 1
    return split * (q + offset + 2 - split) + (size - split) * (
        2 * q + offset + 3 - 2 * (split + size)
    )


def triples(weight, gain):
    """Count positive-slot triples supporting at least gain extra orders."""
    offset = 2 * gain // 3
    last = (weight - gain) // 3
    # q = weight-gain-3*ell. On either side of 2*q = offset,
    # the summand is quadratic in ell on each parity class.
    cut = min(last + 1, max(0, (2 * (weight - gain) - offset + 5) // 6))
    count = 0
    for start, stop in ((0, cut), (cut, last + 1)):
        for first in (start, start + 1):
            length = (stop - first + 1) // 2
            if length <= 0:
                continue
            q = weight - gain - 3 * first
            a = slice_count(q, offset)
            count += length * a
            if length >= 2:
                b = slice_count(q - 6, offset)
                count += length * (length - 1) // 2 * (b - a)
            if length >= 3:
                c = slice_count(q - 12, offset)
                count += length * (length - 1) * (length - 2) // 6 * (c - 2 * b + a)
    return count


def statistics(base, weight, degree):
    """Count support and rank by summing columns and their order increments."""
    assert degree >= base + weight - 1
    # For every weight budget track sums of 1, x and binomial(x,2).
    stats = [(1, 0, 0)] * (weight + 1)
    for step in (1, 2, 3):
        for j in range(step, weight + 1):
            a, b, c = stats[j]
            n, x, pairs = stats[j - step]
            stats[j] = (a + n, b + x + n, c + pairs + x)
    groups, linear, pairs = stats[weight]
    size = groups * (degree + 1) - linear
    total = groups * degree * (degree + 1) // 2 - pairs
    rank = groups * base * (base + 1) // 2
    for gain in range(1, min(weight, 3 * base // 4) + 1):
        rank -= (base - gain + 1 - (gain + 2) // 3) * triples(weight, gain)
    return groups, size, total, rank


def threshold(base, weight, degree):
    groups, size, total, rank = statistics(base, weight, degree)
    slope = (2 * size + groups) // (2 * groups)
    assert N * base >= max(AGREEMENTS) * slope
    coef = Fraction(slope * (2 * size - groups * slope), 2)
    assert coef > 0
    required = max(
        Fraction(a, N) ** 2
        + (
            Fraction(D * total - (base - 1) * a * size, N)
            + rank
            + Fraction(groups * (slope + 1), 2)
        )
        / coef
        for a in AGREEMENTS
    )
    return required, slope, (groups, size, total, rank)


def direct_test():
    """Compare both accelerated sums to triangular acceptance on small supports."""
    for weight in range(17):
        for base in (1, 4, 9, 19):
            degree = base + weight - 1
            groups = size = total = rank = 0
            for last in range(weight // 3 + 1):
                for j in range((weight - 3 * last) // 2 + 1):
                    for i in range(weight - 3 * last - 2 * j + 1):
                        groups += 1
                        z = weight - i - 2 * j - 3 * last
                        for b in range(degree - i - j - last + 1):
                            size += 1
                            total += b + i + j + last
                            best = 0
                            for delta in range(1, weight + 1):
                                u = (delta + 2) // 3
                                v = max(0, (delta - i - u + 1) // 2)
                                if u <= b and u + v <= z and delta <= i + j + z:
                                    best = delta
                            assert best == min(
                                3 * b, 3 * z, 3 * (i + 2 * z) // 4, i + j + z
                            )
                            rank += max(0, base - b - best)
            assert statistics(base, weight, degree) == (groups, size, total, rank)


def population(weight, degree):
    """Proper intersection with the prior equation, in filtration (23,12)."""
    lo, hi = AGREEMENTS
    assert 10000 < K < lo <= hi <= N <= 6 * lo and N <= 10 * (lo - K)
    assert max(1, (degree + 22) // 23, (weight + 11) // 12) <= K - 2600
    phi = 6 * (12 * (23 * weight + 11 * degree) + 44 * 11 * weight)
    regular = 4 * phi * (K + 80) ** 3
    assert max(regular, K + 1300) < 2**254
    twice = Fraction(2 * K * N, lo)
    combined = regular + ceil(phi * (1 + twice + twice**2))
    return regular, combined


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    direct_test()
    e = 33000000
    left = 22 * D - Fraction(8, 5) * AGREEMENTS[1] - 7 - 405000 - e
    cost = N // 4 + 19 * (20 * D + 2 * e)
    gap = left**2 - Fraction(208, 1000) * N * Fraction(109, 100) * cost
    assert left > 0 and gap == Fraction(2944828929071510945901, 3125)
    print("squarefree gap:", gap)
    for m, w, v, q, limit in (
        (240, 189, 436, 208000, 10**32),
        (25000, 20067, 45066, 200461, 10**34),
    ):
        target = Fraction(q, 10**6)
        required, slope, stats = threshold(m, w, v)
        assert required < target
        groups, size, _, _ = stats
        margin = N * (target - required) * slope * (2 * size - groups * slope) / 2
        regular, combined = population(w, v)
        assert regular < combined < limit
        print("profile:", m, w, v, slope, target)
        print("N,Z,P,R:", stats)
        print("minimum surplus (floor):", int(margin))
        print("regular, combined:", regular, combined)


if __name__ == "__main__":
    main()
