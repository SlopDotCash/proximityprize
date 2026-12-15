"""Margin-one characteristic exceptions and independent dimension-two MCA checks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import isqrt


def check_characteristic():
    # As in the proof, all exceptional fields have n-1 <= p < 2n-1, 2 <= s <= 5.
    pairs = {
        (s, nu)
        for s in range(2, 6)
        for nu in range(31, 130, 2)
        if 0 <= 128 - (s - 1) * nu <= s
    }
    assert pairs == {(2, 127), (3, 63), (5, 31)}
    candidates = []
    for s, nu in sorted(pairs):
        n = 2**nu
        m = n // 3
        step = n // (s & -s)
        for a in range(n // step, 2 * n // step + 1):
            for sign in (1,) if s % 2 else (-1, 1):
                p = a * step + sign
                if not n - 1 <= p < 2 * n - 1:
                    continue
                ratio = Fraction(p**s, n * 2**128)
                if not Fraction(2, 3) < ratio < Fraction(11, 8):
                    continue
                assert s == 2 and p == 3 * n // 2 + sign
                assert ratio > Fraction(11, 10) and p > 4 * m
                B = p**s // 2**128
                assert B > 4 * m + 5 - 2 * (n // 8)
                for denominator in (4, 8, 16):
                    d = n // denominator - 1
                    e = 2 * m + 1 - d
                    assert B not in (2 * e + 2, 2 * e + 3)
                candidates.append((s, nu, sign))
    assert candidates == [(2, 127, -1), (2, 127, 1)]
    print("Candidates before primality test:", candidates)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def actual_bad(p, grid, received, t):
    """Check all degree-one decodes pinned by two sites, using no head information."""
    # The interpolant of each received coordinate on a pair is unique.
    # For each scalar, group pairs by the polynomial they yield. A polynomial
    # with r hits is produced by exactly binom(r,2) pairs. The hits are joint
    # iff every pair producing it has identical received-coordinate interpolants.
    pairs = []
    for i, x in enumerate(grid):
        for j in range(i):
            inv = pow(x - grid[j], -1, p)
            a = (received[i][0] - received[j][0]) * inv % p
            b = (received[i][1] - received[j][1]) * inv % p
            pairs.append(
                (a, (received[i][0] - a * x) % p, b, (received[i][1] - b * x) % p)
            )
    bad = set()
    for z in range(p):
        groups = {}
        for pair in pairs:
            a, u, b, v = pair
            key = ((a + z * b) % p, (u + z * v) % p)
            first, count, nonjoint = groups.get(key, (pair, 0, False))
            groups[key] = first, count + 1, nonjoint or first != pair
        if any(
            nonjoint and 2 * count >= t * (t - 1)
            for _, count, nonjoint in groups.values()
        ):
            bad.add(z)
    return bad


def check_cyclic(n):
    m = n // 3
    assert n == 3 * m + 2 and m >= 2
    p = next(p for p in range(4 * n + 1, 100 * n + 1, n) if is_prime(p))
    eta = next(
        x
        for x in range(2, p)
        if pow(x, n, p) == 1 and len({pow(x, j, p) for j in range(n)}) == n
    )
    scale = next(x for x in range(1, p) if pow(x, n, p) != 1)
    b = (eta - scale) * pow(scale * (eta - 1), -1, p) % p
    c = scale * b % p
    assert b not in (0, 1) and c not in (0, 1)
    grid = [3 * pow(eta, j, p) % p for j in range(n)]
    received = [((0, 0), (x, 1), (c * x % p, b))[j % 3] for j, x in enumerate(grid)]
    A, B, E = grid[::3], grid[1::3], grid[2::3]
    predicted = {-x % p for x in A + B}
    predicted.update(-scale * x % p for x in A + E)
    predicted.update(-scale * x * pow(eta, -1, p) % p for x in E)
    bad = actual_bad(p, grid, received, m + 2)
    assert len(predicted) == 5 * m + 3 and bad == predicted
    print(
        f"n={n}, p={p}, t={m + 2}: exact bad-label set matches all {len(bad)} predictions"
    )


if __name__ == "__main__":
    check_characteristic()
    for n in (8, 11, 14, 17, 20, 23, 26, 29, 32):
        check_cyclic(n)
