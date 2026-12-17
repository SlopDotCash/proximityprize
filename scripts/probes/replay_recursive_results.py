#!/usr/bin/env python3
"""Exact replay of the list certificates with three resultant eliminations.

The field-uniform theorem is proved in Lean. These checks independently
compare the recursive price with an expanded sum and the original price.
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
        "A": 727179293,
        "m": 203,
        "W": 119,
        "V": 273,
        "c": 39,
        "rank": 627245396,
        "source": 673499616526687275,
        "Z": 11198120,
        "T": 1824531155,
        "budget": 152688064847577740546876680236246011208,
        "floor": 346562532,
    },
    {
        "den": 4,
        "k": 268435456,
        "A": 480325332,
        "m": 206,
        "W": 166,
        "V": 367,
        "c": 55,
        "rank": 1463260527,
        "source": 1571164027876276029,
        "Z": 39468982,
        "T": 8695476013,
        "budget": 152852480866451515624835690687749554366,
        "floor": 593416493,
    },
]


def recursive_cost(k, A, v, c, order):
    if order == 0:
        return v
    p = prod(Fraction(N - k + i, A - k + i) for i in range(1, order + 1))
    regular = p * v * (1 + 2 * k * (v - 1)) ** order
    R = 2 * c * v
    return regular + recursive_cost(k, A, R, R, order - 1)


def replay(r):
    k, A, m, w, v, c = [r[z] for z in ("k", "A", "m", "W", "V", "c")]
    assert k == N // r["den"] and 4 <= k <= A <= N
    assert c == w // 3 and 0 < c and 2 * c * v < N and w + 1 < 216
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
    cubic = v * (1 + 2 * k * (v - 1)) ** 3
    quadratic = v * 2 * c * R * (1 + 2 * k * (R - 1)) ** 2
    p2 = prod(Fraction(N - k + j, A - k + j) for j in (1, 2))
    p3 = p2 * Fraction(N - k + 3, A - k + 3)
    total = p3 * cubic + p2 * quadratic
    num = (N - k + 1) * (N - k + 2) * ((N - k + 3) * cubic + (A - k + 3) * quadratic)
    den = (A - k + 1) * (A - k + 2) * (A - k + 3)
    assert total == Fraction(num, den)
    assert total > P_BLS // 2**128
    # Do not reuse the recurrence for the expanded four-term expression.
    T = 2 * R**2
    U = 2 * T**2
    assert max(k - 1, R, T, U) < P_BLS
    p1 = Fraction(N - k + 1, A - k + 1)
    expanded = p3 * cubic + p2 * R * (1 + 2 * k * (R - 1)) ** 2 + p1 * T * (1 + 2 * k * (T - 1)) + U
    cost = recursive_cost(k, A, v, c, 3)
    assert expanded == cost
    assert r["budget"] - 1 < cost <= r["budget"] <= P_BLS // 2**128
    assert N - A + 1 == r["floor"]
    print(
        f"1/{r['den']} first-failure floor {r['floor']}, certified cost {r['budget']}, "
        f"surplus {source - N * rank}, one-fewer-agreement deficit {N * rank - source + m * z}, guard {U}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r in ROWS:
        replay(r)
