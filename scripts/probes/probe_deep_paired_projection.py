#!/usr/bin/env python3
"""Replay the two-output, six-field-draw quartic test.

See deep-paired-projection.md for the written two-cover argument.
The scalar beta is sampled independently using the reported extra bits.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from fractions import Fraction as Q
from itertools import product
from math import isqrt

from probe_deep_quartic_projection import ZERO, ONE, THETA, denominator, multiply, power
from replay_pinned_list_floors import N, P_BLS, ROWS


def intermediate(coefficients, z, beta, k, q=P_BLS, c=5):
    """Coordinates along theta, theta^2, theta^3 after quotienting by F_q."""
    if len(z) != 4 or len(coefficients) > k or not 0 <= beta < q:
        raise ValueError("Expected a quartic point, a field scalar and at most k coefficients")
    w = denominator(z, k, q, c)
    if w == ZERO:
        w = ONE
    y = ZERO
    offset = 0
    for a in reversed(coefficients):
        t = multiply(y, z, q, c)
        y = ((t[0] + a) % q,) + t[1:]
        offset = beta * (offset + a) % q
    inv = power(w, q**4 - 2, q, c)
    _, b, d, e = multiply(y, inv, q, c)
    return b, (d + offset) % q, e


def project(y, mask, q):
    if len(mask) != 2:
        raise ValueError("Expected two independent mask entries")
    return tuple((y[i] + mask[i] * y[2]) % q for i in range(2))


def reply(coefficients, z, beta, mask, k, q=P_BLS, c=5):
    """Honest two-element reply to one seed shared across all input rows."""
    return project(intermediate(coefficients, z, beta, k, q, c), mask, q)


def bits_for_size(x):
    """Ceiling log2 of a positive rational lower bound on support size."""
    assert x > 1
    b = ((x.numerator - 1) // x.denominator).bit_length()
    assert 2 ** (b - 1) < x <= 2**b
    return b


def support_limits(k, e, L, plane_cap):
    """Bounds from averaging on a residual four-dimensional subspace."""
    q = P_BLS
    triple_cap = ((Q((q - 1) ** 2, 2**128 * q) - (e + 1)) / L) ** 3
    results = []
    for b, j, cap in ((3, 1, triple_cap), (2, 2, plane_cap)):
        avg = Q(1)
        for i in range(j):
            avg *= Q(q ** (4 - b) - q**i, q**4 - q**i)
        # Maximum permitted probability mass on maps killing a four-space.
        mass = (cap / q ** (b * j) - avg) / (1 - avg)
        assert 0 < mass < 1
        results.append(bits_for_size(((k - 4) // b) / mass))
        if b == 2:
            assert mass < Q(k - 4, q**4)
            results.append(bits_for_size((k - 4) ** 2 / (mass * q**4)))
    return tuple(results)


def check_profile(row, expected):
    q = P_BLS
    k, A, L = (row[t] for t in ("k", "A", "budget"))
    m = 6 * (k // 4)
    assert k * row["den"] == N == 2**30 and k < A <= N
    assert row["floor"] == N - A + 1 and k % 4 == 0 and m < q
    assert (q - 1) % k == 0 and k & (k - 1) == 0 and pow(5, (q - 1) // 2, q) == q - 1
    assert 2 * (m - (k - 1)) > k
    # q^4 times the allowable joint-kernel probability for a fixed plane.
    D = Q(N * (N - k + 1), A - k + 1)
    margin = Q((q - 1) ** 2, 2**128 * q) - D
    assert margin > 0
    cap = (margin / L) ** 4
    delta = Q(6 * m**4, isqrt(q)) + Q(8 * m * m + 2, q)

    def bound(a):
        return (1 + Q(1, q)) * (1 + delta) + Q(k * (m * m + 1), 2**a)

    a = next(b for b in range(q.bit_length()) if bound(b) <= cap)
    assert 0 < a == expected and 2**a < q and bound(a) < cap < bound(a - 1)
    # A second, cleared comparison, using ceil(sqrt(q)) in the numerator.
    c0 = A - k + 1
    numerator = (q - 1) ** 2 * c0 - 2**128 * q * N * (N - k + 1)
    divisor = 2**128 * q * c0 * L
    count = q + 8 * m * m + 2 + 6 * m**4 * (isqrt(q) + 1)
    assert (
        numerator > 0
        and count * (q + 1) * 2**a + q**2 * k * (m * m + 1)
        < Q(numerator, divisor) ** 4 * q**2 * 2**a
    )
    f, g = (q - 1, 3, 7, 2), (2, 11, q - 3, 9)
    mask = (11, q - 17)
    for z in (ONE, ZERO, THETA, (8, 7, 3, 1)):
        for beta in (0, 1, 2**a - 1):
            y = reply(f, z, beta, mask, k)
            t = reply(g, z, beta, mask, k)
            assert reply([(a0 + 4 * b0) % q for a0, b0 in zip(f, g)], z, beta, mask, k) == tuple(
                (u + 4 * v) % q for u, v in zip(y, t)
            )
            if z == ONE:
                assert y == (0, beta * sum(v * pow(beta, i, q) for i, v in enumerate(f)) % q)
    ppm = -((-(bound(a) - 1) * 10**6) // 1)
    limits = support_limits(k, N - A, L, cap)
    assert (
        limits
        == {2: (798, 1053, 63), 4: (798, 1053, 62), 8: (800, 1055, 63), 16: (796, 1051, 59)}[
            row["den"]
        ]
    )
    print(f"1/{row['den']} | {N-A:,} | {a} | {ppm:,} | {int((cap-1)*10**6):,} | {limits}")


def toy():
    # This field is too small for the curve estimates. Check the underlying
    # algebra exhaustively on all projected pairs and all quartic points.
    q, c, k = 5, 2, 16
    coords = list(product(range(q), repeat=3))
    masks = list(product(range(q), repeat=2))
    zero = (0, 0, 0)
    for y, t in product(coords, repeat=2):
        killed = sum(project(y, mask, q) == project(t, mask, q) == (0, 0) for mask in masks)
        lines = int(t == zero) + sum(
            all((a + i * b) % q == 0 for a, b in zip(y, t)) for i in range(q)
        )
        if y == t == zero:
            assert killed == q * q and lines == q + 1
        else:
            assert killed <= lines <= 1
    theta2 = multiply(THETA, THETA, q, c)
    assert power(theta2, q * q, q, c) == theta2 != power(theta2, q, q, c)
    # For f=1+X and g=X, direct comparison with the original extension
    # equation, including the exceptional point. Both offsets have degree ≤2.
    for z in product(range(q), repeat=4):
        w = denominator(z, k, q, c)
        if w == ZERO:
            assert z == ONE
            w = ONE
        inv = power(w, q**4 - 2, q, c)
        values = [multiply(((z[0] + a) % q,) + z[1:], inv, q, c) for a in (1, 0)]
        roots = 0
        for beta in range(q):
            ys = [intermediate((a, 1), z, beta, k, q, c) for a in (1, 0)]
            for y, y0, a in zip(ys, values, (1, 0)):
                assert y == (y0[1], (y0[2] + beta * (a + beta)) % q, y0[3])
            if ys == [zero, zero]:
                assert all(power(v, q * q, q, c) == v for v in values)
                roots += 1
        assert roots <= 2


if __name__ == "__main__":
    from argparse import ArgumentParser

    ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    toy()
    print(
        "rate | errors | extra bits | correction ≤ ppm | allowance ≥ ppm | support bits (three, two, beta)"
    )
    for row in ROWS:
        check_profile(row, {2: 94, 4: 92, 8: 91, 16: 86}[row["den"]])
