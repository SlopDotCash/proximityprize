#!/usr/bin/env python3
"""Independent integer checks of the weighted list certificates.

The operational theorems in WeightedBls*.lean are proved in Lean.
This replay verifies the interpolation margin, the first adjacent failure
of this fixed certificate and the exact cost of all rounds of counting.
"""

import sys
from fractions import Fraction
from math import prod
from replay_flag_lower_rates import rank_closed

N = 2**30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ROWS = [
    {
        "den": 2,
        "k": 536870912,
        "A": 725979861,
        "m": 592,
        "W": 348,
        "V": 796,
        "c": 116,
        "u": 2,
        "b": 9,
        "J": 4724,
        "cost": 9399,
        "M": 12760,
        "rank": 125042302824,
        "source": 134263150544970837538,
        "Z": 768900272,
        "T": 365441420066,
        "budget": 153916265199270856767560966756581666904,
        "floor": 347761964,
    },
    {
        "den": 4,
        "k": 268435456,
        "A": 479082834,
        "m": 537,
        "W": 433,
        "V": 958,
        "c": 144,
        "u": 25,
        "b": 107,
        "J": 70281,
        "cost": 139977,
        "M": 272890200,
        "rank": 168372793871,
        "source": 180788911573378632234,
        "Z": 1756731933,
        "T": 1010153778416,
        "budget": 153848539561498898475725603123241461091,
        "floor": 594658991,
    },
    {
        "den": 8,
        "k": 134217728,
        "A": 316719886,
        "m": 525,
        "W": 521,
        "V": 1238,
        "c": 173,
        "u": 17,
        "b": 81,
        "J": 63247,
        "cost": 126055,
        "M": 77535640,
        "rank": 252531102164,
        "source": 271153206722016102071,
        "Z": 4008422166,
        "T": 2945653924627,
        "budget": 153994779314379109405525912441331008189,
        "floor": 757021939,
    },
    {
        "den": 16,
        "k": 67108864,
        "A": 210474786,
        "m": 521,
        "W": 625,
        "V": 1631,
        "c": 208,
        "u": 11,
        "b": 60,
        "J": 55441,
        "cost": 110560,
        "M": 19541401,
        "rank": 393788836846,
        "source": 422827547613926533680,
        "Z": 9278395035,
        "T": 8860480760810,
        "budget": 154000913639666208523186340788989735240,
        "floor": 863267039,
    },
]


def source_moments(w, v):
    """Sum the count and degree over i in one arithmetic progression."""
    z = twice_t = 0
    assert v >= w
    for a in range(w // 3 + 1):
        for j in range((w - 3 * a) // 2 + 1):
            # For i = 0,...,s-1, the total degree ranges from a+j+i through v.
            s = w - 3 * a - 2 * j + 1
            x = j + a
            b = s * (s - 1) // 2
            c = s * (s - 1) * (2 * s - 1) // 6
            z += s * (v + 1 - x) - b
            twice_t += s * (v * (v + 1) - x * (x - 1)) - (2 * x - 1) * b - c
    assert twice_t % 2 == 0
    return z, twice_t // 2


def replay(row):
    k, A, m, w, v, c, u, b = (row[key] for key in ("k", "A", "m", "W", "V", "c", "u", "b"))
    assert k == N // row["den"] and 4 <= k <= A <= N
    assert c == w // 3 and c > 0 and 2 * c * v < N
    assert m * (A - 1) > (k - 1) * v
    z, t = source_moments(w, v)
    assert (z, t) == (row["Z"], row["T"])
    r = rank_closed(m, w, w, v)
    assert r == row["rank"]
    source = m * A * z - (k - 1) * t
    assert source == row["source"] and source > N * r >= source - m * z
    assert (N * r + (k - 1) * t) // (m * z) + 1 == A
    grade = u * v + b * w
    delta = max(0, grade - u - 3 * b)
    cost = max(u, b + 2 * delta)
    sheets = prod(u + b * i for i in range(4))
    assert (grade, cost, sheets) == (row["J"], row["cost"], row["M"])
    assert 0 < u <= b + delta and 0 < b and u + 3 * b <= k - 1
    rate = Fraction(k * N, A)
    assert sheets <= rate * cost
    x = 2 * c * v
    y = 2 * x * x
    last = 2 * y * y
    assert 2 <= v < x < y < last and max(k - 1, last) < P_BLS
    regular = Fraction(grade, sheets) * (rate * cost) ** 3
    singular = x * (2 * (x - 1) * rate) ** 2 + y * 2 * (y - 1) * rate + last
    # Check a separately cleared integer inequality, including the ceiling.
    h = k * N
    den = sheets * A**3
    num = grade * (cost * h) ** 3 + sheets * A * (
        x * (2 * (x - 1) * h) ** 2 + A * y * 2 * (y - 1) * h + A * A * last
    )
    assert Fraction(num, den) == regular + singular
    assert (num + den - 1) // den == row["budget"] <= P_BLS // 2**128
    old_top = v * (2 * (v - 1) * rate) ** 3
    assert old_top + singular > P_BLS // 2**128
    assert N - A + 1 == row["floor"]
    print(
        f"1/{row['den']} floor {row['floor']}, budget {row['budget']}, "
        f"surplus {source - N * r}, deficit {N * r - source + m * z}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) > 2 or (
        len(sys.argv) == 2 and sys.argv[1] not in {str(r["den"]) for r in ROWS}
    ):
        raise SystemExit("Supply one listed rate denominator or no arguments")
    for profile in ROWS:
        if len(sys.argv) == 1 or profile["den"] == int(sys.argv[1]):
            replay(profile)
