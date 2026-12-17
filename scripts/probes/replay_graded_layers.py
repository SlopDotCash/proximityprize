#!/usr/bin/env python3
"""Exact finite replay for layered Taylor supports.

Each tuple supplies one candidate interpolation certificate. The supporting
area and joint grade come from the actual selected monomials. The rank is
summed as one rectangular prefix plus the changing terminal layers.
No optimizer is used by this verifier.
"""

from fractions import Fraction
from math import prod
import sys

from replay_flag_lower_rates import rank_closed, strip, triples, allowance
from replay_weighted_list_floors import N, P_BLS, source_moments

# Denominator, agreements, multiplicity, total degree, affine weights,
# joint grade, and the first degree of each change in index ceiling.
PROFILES = [
    (
        2,
        725958943,
        598,
        808,
        3,
        13,
        6913,
        [
            (0, 353),
            (775, 352),
            (780, 351),
            (784, 350),
            (788, 349),
            (793, 348),
            (794, 345),
            (795, 342),
            (796, 338),
            (797, 334),
            (798, 330),
            (799, 325),
            (800, 320),
            (801, 315),
            (802, 310),
            (803, 303),
            (804, 297),
            (805, 289),
            (806, 279),
            (807, 267),
            (808, 249),
        ],
        808073237,
        387784797048,
        132818857531,
    ),
    (
        4,
        479078959,
        541,
        965,
        4,
        17,
        11197,
        [(0, 437), (943, 436), (947, 435), (951, 434), (955, 433), (960, 432), (964, 431)],
        1816520756,
        1052028169639,
        175467978496,
    ),
    (
        8,
        316715794,
        530,
        1250,
        4,
        19,
        14853,
        [
            (0, 525),
            (1220, 524),
            (1225, 523),
            (1230, 522),
            (1234, 521),
            (1239, 520),
            (1244, 519),
            (1249, 518),
        ],
        4139844143,
        3069458083475,
        263504631907,
    ),
    (
        16,
        210471382,
        526,
        1649,
        3,
        16,
        14894,
        [
            (0, 631),
            (1600, 630),
            (1605, 629),
            (1611, 628),
            (1616, 627),
            (1621, 626),
            (1627, 625),
            (1632, 624),
            (1637, 623),
            (1643, 622),
            (1648, 621),
        ],
        9646246710,
        9305802968740,
        412961758187,
    ),
]


def terminal(m, w, t):
    """Sum by the second and third jet, using the terminal-layer simplification."""
    assert w <= t
    h = max(0, m + w - t)
    assert 2 * h <= w
    if not h:
        return 0
    return sum(
        strip(max(0, h - j - 2 * a), 4, w + 1 - 3 * a - 2 * j)
        for a in range(w // 3 + 1)
        for j in range((w - 3 * a) // 2 + 1)
    )


def direct(m, w, t):
    return sum(
        max(0, m - (t - x) - min(3 * (t - x), allowance(w, i, j, a)))
        for i, j, a in triples(w)
        if (x := i + j + a) <= t
    )


def controls():
    for w in range(1, 19):
        for m in range(1, 25):
            for t in range(w, m + w + 3):
                if 2 * (m + w - t) <= w:
                    assert direct(m, w, t) == terminal(m, w, t)


def replay(profile):
    d, A, m, v, u, b, J, bands, Z, T, R = profile
    k = N // d
    assert d in (2, 4, 8, 16) and 4 <= k <= A <= N and u > 0 and b > 0
    assert bands[0][0] == 0 and bands[-1][0] <= v
    assert all(i < j and w > z >= 0 for (i, w), (j, z) in zip(bands, bands[1:]))
    bounds = [max(i for i, (start, _) in enumerate(bands) if start <= t) for t in range(v + 1)]
    W = [bands[i][1] for i in bounds]
    assert max(u * t + b * W[t] for t in range(v + 1)) <= J < u * v + b * W[0]
    assert m * (A - 1) > (k - 1) * v
    h = bands[1][0]
    assert h > W[0]
    z, ts = source_moments(W[0], h - 1)
    r = rank_closed(m, W[0], W[0], h - 1)
    for t in range(h, v + 1):
        w = W[t]
        assert w <= t
        # Y0 absorbs the remaining degree for every legal triple at this t.
        count = sum(
            w - 3 * a - 2 * j + 1 for a in range(w // 3 + 1) for j in range((w - 3 * a) // 2 + 1)
        )
        z += count
        ts += t * count
        r += terminal(m, w, t)
    assert (z, ts, r) == (Z, T, R)
    gap = m * A * z - (k - 1) * ts - N * r
    assert 0 < gap <= m * z
    c = W[0] // 3
    x = 2 * c * v
    y = 2 * x * x
    assert 1 < x < N and max(k - 1, 2 * y * y) < P_BLS
    delta = max(0, J - u - 3 * b)
    cost = max(u, b + 2 * delta)
    sheets = prod(u + i * b for i in range(4))
    q = Fraction(k * N, A)
    assert u + 3 * b <= k - 1 and u <= b + delta and sheets <= q * cost
    lower = x * (2 * (x - 1) * q) ** 2 + y * 2 * (y - 1) * q + 2 * y * y
    price = Fraction(J, sheets) * (q * cost) ** 3 + lower
    assert price <= P_BLS // 2**128
    print(
        f"1/{d} first failure >= {N - A + 1}, margin {gap}, next deficit {m * z - gap}, "
        f"charge {-(-price.numerator // price.denominator)}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in {"2", "4", "8", "16"}):
        raise SystemExit("Usage: replay_graded_layers.py [2|4|8|16]")
    controls()
    for p in PROFILES:
        if len(sys.argv) == 1 or p[0] == int(sys.argv[1]):
            replay(p)
