"""Verify compatible-exchanges.md using only integer and rational arithmetic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb

P = 167772161
SCALE = 2**128


def certified_prime(b, bits):
    """Every prime divisor is 1 modulo 2**bits and exceeds the square root."""
    assert 0 < b < 2**bits and b % 2
    p = b * 2**bits + 1
    assert pow(3, (p - 1) // 2, p) == p - 1
    return p


def charge(n, d, triple):
    """Preliminary charge for exponents 0,d with 0 < d < n/2."""
    h = n // 2
    i, j, k = triple
    diffs = j - i, k - j, k - i
    if h in diffs:
        return 3
    sums = (i + j) % n, (i + k) % n, (j + k) % n
    if d in sums:
        return 2 if h in triple and d + h in triple else 0
    return 6 if d in diffs or n - d in diffs or d + h in sums else 3


def possible_thirds(n, d, triple):
    """Both other pairs must be antipodal or reflected for a six-unit charge."""
    h = n // 2
    products = {(a + b) % n for a, b in combinations(triple, 2)}
    return (products | {h}) & ({(s - d) % n for s in products} | {d + h})


def pair_caps(n, d, root):
    """Maximize a pair's charge over ratio classes and their subsets."""
    assert 0 < d < n // 2
    zd = pow(root, d, P)
    ratios = {}
    for i in range(1, n):
        if i != d:
            x = pow(root, i, P)
            ratios[i] = (x - 1) * pow(x - zd, -1, P) % P
    groups = defaultdict(list)
    for triple in combinations(ratios, 3):
        value = charge(n, d, triple)
        if value:
            i, j, k = triple
            key = ratios[i] * ratios[j] * ratios[k] % P
            groups[key].append((value, triple))

    # All subsets have charge at most the whole group's preliminary sum.
    upper = [sum(v for v, _ in group) for group in groups.values()]
    raw = max(upper)
    best = 0
    for bound, group in sorted(zip(upper, groups.values()), key=lambda item: -item[0]):
        if bound <= best:
            break
        for size in range(len(group), 0, -1):
            if 6 * size <= best:
                break
            for subset in combinations(group, size):
                cost = sum(v for v, _ in subset)
                if cost <= best:
                    continue
                blocked = {a for _, triple in subset for a in triple} | {0, d}
                for value, triple in subset:
                    if value == 6 and possible_thirds(n, d, triple) <= blocked:
                        cost -= 3
                best = max(best, cost)
    return raw, best


def columns(n, weights):
    """Optimize pair sums inside a parity class, then weight the columns."""
    h = n // 2
    e, t = h - 2, h + 2
    dp = [0, 0]
    for weight in reversed(weights[1:]):
        m = len(dp) - 1
        dp = [
            max(
                dp[a] + dp[s - a] + weight * a * (s - a)
                for a in range(max(0, s - m), min(s, m) + 1)
            )
            for s in range(2 * m + 1)
        ]
    assert len(dp) == h + 1
    degrees = [
        (dp[r] + dp[e - r] + weights[0] * r * (e - r)) // 6 for r in range(e + 1)
    ]
    width = e + t * comb(e, 2)
    assert 2 * width > 9 * max(degrees)
    prices = [Fraction(2, 2 * width - 9 * x) for x in degrees]
    total = sum(
        comb(h, j) * comb(h, e - 1 - j) * max(prices[max(j - 1, 0) : j + 3])
        for j in range(e)
    )
    return min(degrees), max(degrees), width, int(total)


def verify(n, expected, old, witness):
    h = n // 2
    root = pow(370529, 128 // n, P)
    assert pow(root, h, P) == P - 1
    for delta in range(1, n):
        d = delta & -delta
        unit = pow(delta // d, -1, n // d)
        assert unit % 2 and unit * delta % n == d and unit * h % n == h
    triple = (2, 3, 4)
    assert charge(n, 1, triple) == 6 and 5 in possible_thirds(n, 1, triple)
    assert charge(n, 5, triple) == charge(n, 4, (1, 2, 3)) == 0
    caps = [pair_caps(n, 1 << j, root) for j in range(n.bit_length() - 2)]
    raw, weights = zip(*caps, (0, 0))
    result = columns(n, weights)
    assert (weights, *result) == expected
    lower = result[-1]
    assert SCALE * lower > 2 ** (7 * n // 4)
    assert comb(n, h + 1) % n == 0
    upper = comb(n, h + 1) // n - 1
    prime = certified_prime(witness, 128)
    assert (prime - 1) % n == 0 and lower <= prime // SCALE < old <= upper
    split = comb(n, n // 4)
    assert comb(n, n // 16) < comb(n, n // 8) < lower
    if n == 64:
        assert columns(n, raw)[-1] == 154195843895543
        assert split == 488526937079580
        assert split // 17 == 28736878651740 < lower < split <= upper
        assert upper == 27767032438524098
    else:
        assert split < lower
        assert upper == 184239584937908329739504521356773474
    print(n, weights, *result, upper, "prime coefficient", witness)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    assert certified_prime(5, 25) == P
    verify(
        64,
        ((15, 21, 18, 21, 18, 0), 1262, 1403, 14820, 152206384667572),
        172485915256866,
        152206384667995,
    )
    verify(
        128,
        (
            (15, 21, 21, 21, 21, 21, 0),
            5657,
            6513,
            124868,
            209614415175833911804383272254913,
        ),
        218670697233063495179375049609398,
        209614415175833911804383272254963,
    )
