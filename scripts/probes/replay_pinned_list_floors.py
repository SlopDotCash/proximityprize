#!/usr/bin/env python3
"""Exact replay of the pinned Taylor list counts at all four rates.

The field-uniform theorem is proved in Lean. These checks independently
compare the recursive price with an expanded sum and the unpinned price.
No sampling, floating point, optimizer, or native evaluation is used as proof.
"""

from fractions import Fraction
from math import prod
from replay_flag_lower_rates import triples, allowance, rank_closed

N = 2**30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ROWS = [
    {
        "den": 2,
        "k": 536870912,
        "A": 726479041,
        "m": 330,
        "W": 194,
        "V": 443,
        "c": 64,
        "rank": 6910745930,
        "source": 7420356949760508215,
        "Z": 75955836,
        "T": 20096357215,
        "budget": 152897994896295316042862945298145660764,
        "floor": 347262784,
    },
    {
        "den": 4,
        "k": 268435456,
        "A": 479665968,
        "m": 307,
        "W": 248,
        "V": 546,
        "c": 82,
        "rank": 10556865483,
        "source": 11335348045235141508,
        "Z": 191427453,
        "T": 62785189684,
        "budget": 153418452727377499823100066641222991503,
        "floor": 594075857,
    },
    {
        "den": 8,
        "k": 134217728,
        "A": 317295506,
        "m": 286,
        "W": 284,
        "V": 674,
        "c": 94,
        "rank": 12402816486,
        "source": 13317422874036059452,
        "Z": 359560968,
        "T": 143881752668,
        "budget": 154005882061731594184717194011971870019,
        "floor": 756446319,
    },
    {
        "den": 16,
        "k": 67108864,
        "A": 210996451,
        "m": 267,
        "W": 321,
        "V": 834,
        "c": 107,
        "rank": 14314425803,
        "source": 15369997795000781850,
        "Z": 652785264,
        "T": 318964531626,
        "budget": 153607481441334012659822955558440096177,
        "floor": 862745374,
    },
]


def price(k, A, v, c, order, pinned):
    if order == 0:
        return v
    if pinned:
        unit = Fraction(k * N * max(1, 2 * (v - 1)), A) ** order
    else:
        P = prod(Fraction(N - k + i, A - k + i) for i in range(1, order + 1))
        unit = P * (1 + 2 * k * (v - 1)) ** order
    R = 2 * c * v
    return unit * v + price(k, A, R, R, order - 1, pinned)


def replay(r):
    k, A, m, w, v, c = [r[z] for z in ("k", "A", "m", "W", "V", "c")]
    assert k == N // r["den"] and 4 <= k <= A <= N
    assert c == w // 3 and 0 < c and 2 * c * v < N
    assert m * (A - 1) > (k - 1) * v
    rank = source = z = t_sum = 0
    counts = [0] * (v + 1)
    for i, j, a in triples(w):
        x = i + j + a
        d = allowance(w, i, j, a)
        # Direct contact sum, without truncated-progression formulas.
        rank += sum(max(0, m - b - min(3 * b, d)) for b in range(min(m, v + 1 - x)))
        source += sum(m * A - (k - 1) * t for t in range(x, v + 1))
        z += v + 1 - x
        t_sum += (v + x) * (v + 1 - x) // 2
        counts[x] += 1
    for t in range(1, v + 1):
        counts[t] += counts[t - 1]
    # The capped count stabilizes for t >= w, including t beyond the old evaluator range.
    assert all(q == counts[min(t, w)] for t, q in enumerate(counts))
    other_source = sum(q * (m * A - (k - 1) * t) for t, q in enumerate(counts))
    assert rank == rank_closed(m, w, w, v) == r["rank"]
    assert source == other_source == m * A * z - (k - 1) * t_sum == r["source"]
    assert z == r["Z"] and t_sum == r["T"]
    assert source > N * rank >= source - m * z
    R = 2 * c * v
    T = 2 * R * R
    U = 2 * T * T
    assert max(k - 1, R, T, U) < P_BLS
    # This is the checked guard under which 2(x-1) is already at least one.
    assert min(v, R, T) >= 2
    h = 2 * k * N
    numerator = (
        v * (h * (v - 1)) ** 3 + A * R * (h * (R - 1)) ** 2 + A**2 * T * (h * (T - 1)) + A**3 * U
    )
    expanded = Fraction(numerator, A**3)
    cost = price(k, A, v, c, 3, True)
    assert cost == expanded
    assert r["budget"] - 1 < cost <= r["budget"] <= P_BLS // 2**128
    assert price(k, A, v, c, 3, False) > P_BLS // 2**128
    assert N - A + 1 == r["floor"]
    print(
        f"1/{r['den']} floor {r['floor']}, cost {r['budget']}, "
        f"surplus {source - N * rank}, deficit {N * rank - source + m * z}, guard {U}",
        flush=True,
    )


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in {"2", "4", "8", "16"}):
        raise SystemExit("Usage: replay_pinned_list_floors.py [2|4|8|16]")
    for r in ROWS:
        if len(sys.argv) == 1 or r["den"] == int(sys.argv[1]):
            replay(r)
