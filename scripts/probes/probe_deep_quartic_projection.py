#!/usr/bin/env python3
"""Four draws for three simultaneous replies at the pinned BLS radii.

The point-count argument is in deep-quartic-projection.md. This checks its
integer bounds and the linear response rule, including the exceptional point.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt

from probe_deep_linear_checks import multiply
from replay_pinned_list_floors import N, P_BLS, ROWS


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
THETA = (0, 1, 0, 0)


def subtract(x, y, q):
    return tuple((a - b) % q for a, b in zip(x, y))


def power(x, n, q, c):
    if n < 0:
        raise ValueError("Negative exponent")
    out = ONE
    while n:
        if n & 1:
            out = multiply(out, x, q, c)
        x = multiply(x, x, q, c)
        n >>= 1
    return out


def denominator(z, k, q, c):
    if k % 4 or not 0 < k:
        raise ValueError("Expected positive multiple of four")
    h = k // 4
    return multiply(
        power(subtract(z, ONE, q), 5 * h, q, c), subtract(power(z, h, q, c), THETA, q), q, c
    )


def reply(coefficients, z, k, q=P_BLS, c=5):
    """Coefficients and quartic coordinates are ordered by increasing powers.
    z is one fresh uniform quartic point. The dimension k is fixed by the code,
    even if the input is a shorter coefficient vector with implicit zeros.
    """
    if len(z) != 4 or len(coefficients) > k:
        raise ValueError("Invalid point or message length")
    value = ZERO
    for a in reversed(coefficients):
        y = multiply(value, z, q, c)
        value = ((y[0] + a) % q,) + y[1:]
    w = denominator(z, k, q, c)
    if w == ZERO:
        w = ONE
    i = next(j for j, b in enumerate(w) if b)
    return tuple((w[i] * value[j] - w[j] * value[i]) % q for j in range(4) if i != j)


def check_profile(row):
    q = P_BLS
    k, A, L = (row[x] for x in ("k", "A", "budget"))
    m = 6 * (k // 4)
    h = k // 4
    assert k * row["den"] == N == 2**30 and k == 4 * h and k & (k - 1) == 0
    assert (q - 1) % k == 0 and pow(5, (q - 1) // 2, q) == q - 1
    assert k < A <= N and row["floor"] == N - A + 1
    assert 3 <= h and m < q and 5 * h - (k - 1) > h
    assert m - (k - 1) > m // 3
    assert (q - 1) % 4 == 0 and (k // 4) % 2 == 0
    # A root of X^k-5 has exact k-cycle under Frobenius.
    root = pow(5, (q - 1) // k, q)
    assert pow(root, k, q) == 1 and pow(root, k // 2, q) == q - 1
    conjugates = [power(THETA, pow(q, i), q, 5) for i in range(4)]
    assert len(set(conjugates)) == 4
    assert all(multiply(x, y, q, 5) != ONE for x, y in product(conjugates, repeat=2))
    # Strict rational upper bound for the correction in the point estimate.
    correction = Q(6 * m**4, isqrt(q)) + Q(8 * m * m + 2, q)
    # Cubing the nonnegative margin after the two projection losses.
    R = 2**128
    D = (q - 1) ** 2 - R * q * (N - A + 1)
    slack = Q(D, R * q * L) ** 3 - 1
    assert D > 0 and 0 < correction < slack
    assert (R * q * L) ** 3 * (q + 8 * m * m + 2 + 6 * m**4 * (isqrt(q) + 1)) < D**3 * q
    # Independent controls on the actual message map.
    for z in (ONE, ZERO, THETA, (1, 2, 3, 7), (q - 11, 0, 0, 1)):
        assert (denominator(z, k, q, 5) == ZERO) == (z == ONE)
        f, g = [4, 8, 11, q - 3], [q - 9, 0, 1, 17]
        y = reply(f, z, k)
        t = reply(g, z, k)
        assert reply([(a + 9 * b) % q for a, b in zip(f, g)], z, k) == tuple(
            (a + 9 * b) % q for a, b in zip(y, t)
        )
    print(f"1/{row['den']} | {m:,} | {ceil_ppm(correction):,} | {int(slack*10**6):,}")


def ceil_ppm(x):
    return -((-x * 10**6) // 1)


def toy():
    q, c, k = 5, 2, 16
    # The toy uses the same degree pattern. Its characteristic is too
    # small for the geometric bound, so test the linear map only.
    assert pow(c, (q - 1) // 2, q) == q - 1
    for z in product(range(q), repeat=4):
        w = denominator(z, k, q, c)
        assert (w == ZERO) == (z == ONE)
        if z == ONE:
            w = ONE
        # Exhaust the kernel of the projection directly through coordinates
        # of an arbitrary extension value, realized by f(THETA).
        i = next(i for i, a in enumerate(w) if a)
        line = {tuple(b * a % q for a in w) for b in range(q)}
        assert len(line) == q
        for y in line:
            assert all((y[j] * w[i] - w[j] * y[i]) % q == 0 for j in range(4))
        for j in range(4):
            if j != i:
                y = tuple(int(r == j) for r in range(4))
                assert y not in line and (y[j] * w[i] - w[j] * y[i]) % q != 0
    w = denominator(THETA, k, q, c)
    assert sum(reply(y, THETA, k, q, c) == (0, 0, 0) for y in product(range(q), repeat=4)) == q
    # Centering Q(Y)=(1+Y)^h - t Y^h gives the advertised two invariants.
    q = 101
    for h in (4, 8, 12, 16):
        for t in range(2, q - 1):
            shift = -pow(1 - t, -1, q) % q

            def coeff(i):
                return (
                    comb(h, i)
                    * (pow(1 + shift, i, q) - t * pow(shift, i, q))
                    * pow(1 - t, -1, q)
                    % q
                )

            a, b = coeff(2), coeff(3)
            assert coeff(1) == 0 and a * b % q
            assert (b * b * comb(h, 2) ** 3 * t + (1 + t) ** 2 * a**3 * comb(h, 3) ** 2) % q == 0


if __name__ == "__main__":
    from argparse import ArgumentParser

    ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    toy()
    print("rate | degree bound | correction ≤ ppm | allowance ≥ ppm")
    for row in ROWS:
        check_profile(row)
