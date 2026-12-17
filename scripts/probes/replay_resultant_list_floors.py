#!/usr/bin/env python3
"""Exact production replay and algebraic boundary controls for resultant list counting.

The field-uniform theorem is proved in Lean. These checks independently
replay the integer certificates and test the role of the algebraic hypotheses.
No sampling, floating point, optimizer, or native evaluation is used as proof.
"""

from fractions import Fraction
from math import prod
from replay_flag_lower_rates import triples, allowance, rank_closed

N = 2**30
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ROWS = [
    {
        "A": 727184321,
        "m": 203,
        "W": 119,
        "V": 272,
        "c": 39,
        "rank": 627205993,
        "source": 673457308054218355,
        "Z": 11147070,
        "T": 1810594505,
        "budget": 152303745467228781456205590954091708125,
        "floor": 346557504,
        "den": 2,
        "k": 536870912,
    },
    {
        "den": 4,
        "k": 268435456,
        "A": 480620919,
        "m": 180,
        "W": 145,
        "V": 320,
        "c": 48,
        "rank": 752835495,
        "source": 808350960980555250,
        "Z": 23141225,
        "T": 4446645350,
        "budget": 91572893653523228364334405785754724131,
        "floor": 593120906,
    },
    {
        "den": 8,
        "k": 134217728,
        "A": 318684882,
        "m": 136,
        "W": 134,
        "V": 320,
        "c": 44,
        "rank": 311694677,
        "source": 334679612198582309,
        "Z": 18733730,
        "T": 3555876613,
        "budget": 27721884708184290070207504562261242486,
        "floor": 755056943,
    },
    {
        "den": 16,
        "k": 67108864,
        "A": 212707713,
        "m": 102,
        "W": 122,
        "V": 320,
        "c": 40,
        "rank": 123696384,
        "source": 132817981225598508,
        "Z": 14545860,
        "T": 2723510804,
        "budget": 8670056356973716426663665517057192959,
        "floor": 861034112,
    },
    {
        "den": 4,
        "k": 268435456,
        "A": 480364814,
        "m": 202,
        "W": 162,
        "V": 360,
        "c": 54,
        "rank": 1313168454,
        "source": 1410003893493556991,
        "Z": 36089452,
        "T": 7792893423,
        "budget": 150927865424543030515865119686180957374,
        "floor": 593377011,
    },
]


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
    assert (num + den - 1) // den == r["budget"] <= P_BLS // 2**128
    # Compare with the previous all-separant charge on precisely this support.
    old_high = sum(t * (1 + 2 * k * (t - 1)) ** 3 for t in range(v - c + 1, v + 1))
    old_low = sum(t * (1 + 2 * k * max(0, t - 1)) ** 2 for t in range(v + 1))
    old_charge = p3 * old_high + p2 * old_low
    assert old_charge > P_BLS // 2**128 > total
    assert N - A + 1 == r["floor"]
    print(
        f"1/{r['den']}: floor={r['floor']}, rank={rank}, source={source}, "
        f"surplus={source - N * rank}, predecessor_deficit={N * rank - source + m * z}, "
        f"requiredBudget={r['budget']}, oldChargeOverBudget={old_charge > P_BLS // 2**128}",
        flush=True,
    )


def algebraic_controls():
    from sympy import Poly, Rational, diff, expand, factorial, resultant, symbols

    x, y0, y1, y2, y3 = symbols("x y0 y1 y2 y3")
    Q = y3**2 - y2
    assert Poly(Q, y3, y2, domain="QQ").is_irreducible
    R = resultant(Q, diff(Q, y3), y3)
    assert R == -4 * y2
    # A three-parameter polynomial solution family; test a rational member exactly.
    p = Rational(3, 8) * x**4 + 2 * x**3 + 4 * x**2 + 5 * x + 7
    jet = {
        y0: p,
        y1: diff(p, x),
        y2: diff(p, x, 2) / factorial(2),
        y3: diff(p, x, 3) / factorial(3),
    }
    assert expand(Q.subs(jet, simultaneous=True)) == 0
    assert expand(diff(Q, y3).subs(jet, simultaneous=True)) != 0
    # Singular solutions of the irreducible equation really need the lower-order branch.
    singular = 5 * x + 7
    jets = {y2: diff(singular, x, 2) / 2, y3: diff(singular, x, 3) / 6}
    assert Q.subs(jets) == diff(Q, y3).subs(jets) == R.subs(jets) == 0
    # Irreducibility and nonzero separant cannot simply be dropped.
    assert resultant(Q**2, diff(Q**2, y3), y3) == 0
    assert Poly(diff(Q, y3), y3, y2, modulus=2).is_zero
    assert Poly(R, y2, modulus=2).is_zero
    assert not Poly(R, y2, modulus=3).is_zero
    # Weight-zero independent variables must not inflate jet degree.
    Qx = y3**2 - x**100
    assert resultant(Qx, diff(Qx, y3), y3) == -4 * x**100
    for a in range(1, 6):
        for b in range(1, 6):
            q = y3**a - y2**b
            res = resultant(q, diff(q, y3), y3)
            degree = Poly(res, y2).degree()
            nu = max(a, b)
            assert degree <= (a - 1) * nu + a * (nu - 1) - a * (a - 1)
    # Padded degree zero gives resultant 1 even for the zero equation.
    # The singular-containment theorem therefore explicitly requires positive top degree.
    print(
        "Exact singular/regular, repeated-factor, characteristic-2, and weighted-degree controls: PASS"
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r in ROWS:
        replay(r)
    algebraic_controls()
    print("All fixed certificates and algebraic controls: PASS")


if __name__ == "__main__":
    main()
