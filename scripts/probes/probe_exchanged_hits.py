#!/usr/bin/env python3
"""Verify the finite steps of docs/research/proximity-gap/exchanged-hits.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, comb

AUX = 167772161
SCALE = 2**160
EXPECTED = {
    64: (172485915256866, 27767032438524099, 180489584578801),
    128: (
        218670697233063495179375049609398,
        184239584937908329739504521356773475,
        222991079922696047073579072252901,
    ),
}


def certify_prime(odd, bits):
    """Proth certificate with witness three."""
    p = (odd << bits) + 1
    assert 0 < odd < 1 << bits and odd % 2
    assert pow(3, (p - 1) // 2, p) == p - 1
    return p


def triple_charge(n, d, i, j, k):
    """The outside pair has exponents 0,d and the removed triple i<j<k."""
    h = n // 2
    if d == h:
        return 0
    products = ((i + j) % n, (j + k) % n, (k + i) % n)
    quotients = (j - i, k - j, k - i)
    if d in products:
        return int(h in quotients or (h in (i, j, k) and h + d in (i, j, k)))
    return 1 + int(d in quotients or n - d in quotients or d + h in products)


def charge_maximum(n, d, powers):
    """Partition every eligible removed triple by its ratio product."""
    ratios = {
        i: (x - 1) * pow(x - powers[d], -1, AUX) % AUX
        for i, x in enumerate(powers)
        if i not in (0, d)
    }
    loads = Counter()
    count = 0
    for i, j, k in combinations(ratios, 3):
        count += 1
        key = ratios[i] * ratios[j] * ratios[k] % AUX
        loads[key] += triple_charge(n, d, i, j, k)
    assert count == comb(n - 2, 3)
    return max(loads.values())


def parity_caps(weights):
    """Maximize over a dyadic tree, independently of the block loss formula."""
    best = [0, 0]
    for weight in reversed(weights):
        child = len(best) - 1
        best = [
            max(
                best[a] + best[s - a] + weight * a * (s - a)
                for a in range(max(0, s - child), min(s, child) + 1)
            )
            for s in range(2 * child + 1)
        ]
    return best


def degrees(n):
    h, g = n // 2, n // 16
    e = h - 2
    root = pow(370529, 128 // n, AUX)
    assert pow(root, h, AUX) == AUX - 1
    powers = [pow(root, i, AUX) for i in range(n)]
    weights = [charge_maximum(n, 1 << j, powers) for j in range(n.bit_length() - 1)]
    assert weights == [6] + [8] * (n.bit_length() - 5) + [7, 8, 0]
    loss = [
        min(
            a * b + 8 * max(a - 2, 0) + 8 * max(b - 2, 0)
            for a in range(5)
            for b in range(5)
            if a + b == s
        )
        for s in range(9)
    ]
    assert loss == [0, 0, 0, 2, 4, 14, 24, 36, 48]
    caps = parity_caps(weights[1:])
    for s in range(h + 1):
        reduction = sum(c * max(0, s - m * g) for c, m in [(2, 2), (8, 4), (2, 6)])
        assert caps[s] == 8 * comb(s, 2) - reduction
    print(f"n={n}   pair caps {weights}   triples {len(weights) * comb(n - 2, 3)}")
    return [(6 * r * (e - r) + caps[r] + caps[e - r]) // 2 for r in range(e + 1)]


def column_sum(n, degree):
    h = n // 2
    e = h - 2
    occupied = e + (h + 2) * comb(e, 2)
    assert (occupied, min(degree), max(degree)) == {
        64: (14820, 1501, 1656),
        128: (124868, 6573, 7384),
    }[n]
    assert 2 * occupied > 9 * max(degree)
    weights = [Fraction(2, 2 * occupied - 9 * d) for d in degree]
    costs = [ceil(w * SCALE) for w in weights]
    exact = Fraction(0)
    rounded = columns = 0
    for j in range(e):
        count = comb(h, j) * comb(h, e - 1 - j)
        columns += count
        exact += count * max(w for r, w in enumerate(weights) if j - 1 <= r <= j + 2)
        rounded += count * max(costs[max(0, j - 1) : j + 3])
    assert columns == comb(n, h + 3)
    assert exact <= Fraction(rounded, SCALE) and int(exact) == rounded // SCALE
    return int(exact)


def check_crossings(n):
    lower, upper_exclusive, witness = EXPECTED[n]
    assert column_sum(n, degrees(n)) == lower
    assert lower * 2**128 > 2 ** (7 * n // 4)
    assert comb(n, n // 2 + 1) == n * upper_exclusive
    prime = certify_prime(witness, 128)
    assert (prime - 1) % n == 0 and lower <= prime // 2**128 < upper_exclusive
    quarter = comb(n, n // 4)
    assert comb(n, n // 16) < comb(n, n // 8) < lower
    if n == 64:
        assert quarter == 488526937079580
        assert quarter // 17 == 28736878651740 < lower < quarter < upper_exclusive
        print(f"  {lower}..{quarter - 1}   first failures 31,48,57,61")
        print(f"  {quarter}..{upper_exclusive - 1}   first failures 31,49,57,61")
    else:
        assert quarter < lower
        print(f"  {lower}..{upper_exclusive - 1}   first failures 63,97,113,121")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    assert certify_prime(5, 25) == AUX
    for length in EXPECTED:
        check_crossings(length)
