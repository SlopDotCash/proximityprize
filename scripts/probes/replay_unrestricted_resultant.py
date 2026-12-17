#!/usr/bin/env python3
"""Exact certificates for unrestricted-source resultant list floors.

Independent direct contact sums and capped column counts check the Lean inputs.
A failed predecessor source test is not a decoding counterexample. No search
optimality or inference from numerical field samples is asserted.
"""

from fractions import Fraction
from math import prod
from replay_flag_lower_rates import triples, allowance, rank_closed

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ROWS = [
    {
        "den": 4,
        "k": 268435456,
        "A": 480356851,
        "m": 203,
        "W": 163,
        "V": 362,
        "c": 53,
        "rank": 1349480097,
        "source": 1448993225185802154,
        "Z": 36944613,
        "T": 8022659157,
        "budget": 153633078696549723948373245002827544879,
        "floor": 593384974,
    },
    {
        "den": 8,
        "k": 134217728,
        "A": 317838248,
        "m": 200,
        "W": 198,
        "V": 471,
        "c": 65,
        "rank": 2101140585,
        "source": 2256082540039949390,
        "Z": 86611041,
        "T": 24211241230,
        "budget": 153220408780339146020199256822915985445,
        "floor": 755903577,
    },
    {
        "den": 16,
        "k": 67108864,
        "A": 211429663,
        "m": 190,
        "W": 228,
        "V": 594,
        "c": 74,
        "rank": 2648109556,
        "source": 2843385997093709304,
        "Z": 168989064,
        "T": 58787781352,
        "budget": 153972883308768517945671336189783822799,
        "floor": 862312162,
    },
]


def pair_count(t, l):
    n = min(l, 2 * t + 1)
    # Equivalent number of pairs of nonnegative integers i,j with i+2j<n.
    unrestricted = (n // 2 + 1) * (n - n // 2)
    a = max(0, n - t)
    return unrestricted - a * max(0, a - 1) // 2


def columns(t, w, c):
    return sum(pair_count(t - b, max(0, w + 1 - 3 * b)) for b in range(min(t, c) + 1))


def controls():
    for t in range(16):
        for w in range(25):
            for c in range(9):
                direct = sum(1 for i, j, a in triples(w) if i + j + a <= t and a <= c)
                assert direct == columns(t, w, c)
    for v in range(1, 25):
        for c in range(1, v + 1):
            R = (2 * c - 1) * v - c * c
            for t in range(1, v + 1):
                for b in range(1, min(c, t) + 1):
                    assert (2 * b - 1) * t - b * b <= R
    print("Unrestricted source and sharp-resultant boundary controls: PASS", flush=True)


def elimination_controls():
    from sympy import Poly, diff, resultant, symbols

    z, u, y = symbols("z u y")
    for v in range(1, 9):
        for c in range(1, min(v, 5) + 1):
            q = u ** (v - c) * z**c + y**v
            res = resultant(q, diff(q, z), z)
            assert res != 0
            assert Poly(res, u, y).total_degree() == (2 * c - 1) * v - c * c
    # A nonzero irreducible equation can have zero separant in small characteristic.
    q = z**2 - u
    assert Poly(diff(q, z), z, u, modulus=2).is_zero
    assert resultant(q * q, diff(q * q, z), z) == 0
    print("Sharp elimination degree, repeated-factor and characteristic controls: PASS", flush=True)


def replay(r):
    k, A, m, w, v, c = (r[z] for z in ("k", "A", "m", "W", "V", "c"))
    assert k == N // r["den"] and 4 <= k <= A <= N
    assert 0 < c <= w // 3 and 2 * c * v < N and v > w and m * (A - 1) > (k - 1) * v
    counts = [0] * (v + 1)
    rank = source = z = t_sum = 0
    for i, j, a in triples(w):
        x = i + j + a
        d = allowance(w, i, j, a)
        # No strip formula: sum the individual nonnegative contact contributions.
        rank += sum(max(0, m - b - min(3 * b, d)) for b in range(min(m, v + 1 - x)))
        if a <= c:
            counts[x] += 1
            z += v + 1 - x
            t_sum += (v + x) * (v + 1 - x) // 2
            source += sum(m * A - (k - 1) * t for t in range(x, v + 1))
    for t in range(1, v + 1):
        counts[t] += counts[t - 1]
    assert all(q == columns(t, w, c) for t, q in enumerate(counts))
    assert rank == rank_closed(m, w, w, v) == r["rank"]
    assert source == sum(q * (m * A - (k - 1) * t) for t, q in enumerate(counts))
    assert source == m * A * z - (k - 1) * t_sum == r["source"]
    assert (z, t_sum) == (r["Z"], r["T"])
    assert source > N * rank >= source - m * z
    R = 2 * c * v
    regular = v * (1 + 2 * k * (v - 1)) ** 3
    singular = R * R * (1 + 2 * k * (R - 1)) ** 2
    p2 = prod(Fraction(N - k + j, A - k + j) for j in (1, 2))
    p3 = p2 * Fraction(N - k + 3, A - k + 3)
    cost = p3 * regular + p2 * singular
    numerator = (N - k + 1) * (N - k + 2) * ((N - k + 3) * regular + (A - k + 3) * singular)
    denominator = (A - k + 1) * (A - k + 2) * (A - k + 3)
    assert cost == Fraction(numerator, denominator)
    assert (numerator + denominator - 1) // denominator == r["budget"] <= P // 2**128
    assert N - A + 1 == r["floor"]
    print(
        f"1/{r['den']}: floor={r['floor']}; source surplus={source - N * rank}; "
        f"fixed-source predecessor deficit={N * rank - source + m * z}; "
        f"required budget={r['budget']}; PASS",
        flush=True,
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    controls()
    elimination_controls()
    for r in ROWS:
        replay(r)
    print("All exact unrestricted-source certificates: PASS", flush=True)


if __name__ == "__main__":
    main()
