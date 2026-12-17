#!/usr/bin/env python3
"""Exact replay of the graded third-order interpolation bridge.

Run: python3 -B scripts/probes/probe_third_graded_bridge.py
Production arithmetic uses integers; small matrices are independent exact
rational checks of the formula, not extrapolation to production fields.
The companion Lean modules prove the field-uniform matrix statements.
"""

from collections import defaultdict
from math import factorial, prod, ceil
from fractions import Fraction
from sympy import Matrix, QQ
from sympy.polys.matrices import DomainMatrix

N, K = 2**30, 2**29
A, M, W, V, H = 729192939, 108, 62, 146, 6315


def triples(t, w):
    for c in range(min(t, w // 3) + 1):
        for b in range(min(t - c, (w - 3 * c) // 2) + 1):
            for a in range(min(t - b - c, w - 3 * c - 2 * b) + 1):
                yield a, b, c


def rank_count(m, w, t):
    result = 0
    for a, b, c in triples(t, w):
        s = t - a - b - c
        slack = w - a - 2 * b - 3 * c
        gain = min(3 * s, 3 * slack, slack + a + b, (6 * slack + 3 * a) // 4)
        result += max(0, m - s - gain)
    return result


def below2(t, length):
    q = min(max(length, 0), 2 * t + 1)
    return (q - q // 2) * (q // 2 + 1) - max(q - t, 0) * max(q - t - 1, 0) // 2


def below3(t, length):
    return sum(below2(t - c, length - 3 * c) for c in range(t + 1))


def coarse_rank(m, w, t):
    return sum(
        min(below3(t, w + m - z - t) - below3(t, w - z - t), below3(t, w + 1) - below3(t, w - z))
        for z in range(w + m)
    )


def matrix_rank(m, w, t):
    """Expand U0=T(V-TB+T²C-T³E), U1=V, U2=B, U3=C.

    Columns are X^x U0^s U1^a U2^b U3^c. Read all coefficients
    of T-degree below m. Displacement blocks are disjoint.
    """
    blocks = defaultdict(list)
    for a, b, c in triples(t, w):
        s = t - a - b - c
        for x in range(max(0, m - s)):
            column = {}
            for e in range(s + 1):
                for cc in range(s - e + 1):
                    for bb in range(s - e - cc + 1):
                        vv = s - e - cc - bb
                        degree = x + s + bb + 2 * cc + 3 * e
                        if degree >= m:
                            continue
                        coeff = factorial(s) // (
                            factorial(vv) * factorial(bb) * factorial(cc) * factorial(e)
                        )
                        column[degree, a + vv, b + bb, c + cc, e] = coeff * (-1) ** (bb + e)
            blocks[x + w - a - 2 * b - 3 * c].append(column)
    rank = 0
    for columns in blocks.values():
        rows = sorted(set().union(*(set(c) for c in columns)))
        if rows:
            matrix = Matrix([[c.get(r, 0) for c in columns] for r in rows])
            rank += DomainMatrix.from_Matrix(matrix).convert_to(QQ).rank()
    return rank


def production():
    ranks = [rank_count(M, W, t) for t in range(V + 1)]
    counts = [below3(t, W + 1) for t in range(V + 1)]
    widths = [M * A - (K - 1) * t for t in range(V + 1)]
    assert min(widths) > 0
    dim = sum(c * x for c, x in zip(counts, widths))
    moment = sum(t * c * x for t, (c, x) in enumerate(zip(counts, widths)))
    rank, rank_moment = sum(ranks), sum(t * r for t, r in enumerate(ranks))
    assert (dim, moment, rank, rank_moment) == (
        29715965587291885,
        1971559192164494383,
        27635402,
        1585120448,
    )
    source = (H + 1) * dim - moment
    rows = N * ((H + 1) * rank - rank_moment)
    assert source - rows == 9199203554061
    assert H * dim - moment - N * (H * rank - rank_moment) == -33479433284576
    # Independent direct enumeration of all jet exponents and scalar heights.
    explicit = sum((M * A - (K - 1) * t) * (H + 1 - t) for t in range(V + 1) for _ in triples(t, W))
    assert explicit == source
    coarse = [coarse_rank(M, W, t) for t in range(V + 1)]
    assert sum(coarse) == 27696089
    assert source < N * sum((H + 1 - t) * r for t, r in enumerate(coarse))
    assert all(r <= c for r, c in zip(ranks, coarse))
    print(f"Production: source={source}; rows={rows}; surplus={source - rows}")
    print(f"H-1 deficit=33479433284576; coarse rank={sum(coarse)}; triangular rank={rank}")
    print(
        f"Weighted scalar equations saved per site={sum((H + 1 - t) * (c - r) for t, (c, r) in enumerate(zip(coarse, ranks)))}"
    )
    # This is an obstruction to the quoted bound, not to actual MCA safety.
    for denominator, degree_min in ((2, 5), (4, 9), (8, 17), (16, 33)):
        k = N // denominator
        assert (1 + 2 * k * (degree_min - 1)) ** 4 >= 2**128
    print("Direct order-three stage obstruction passes at degrees 5,9,17,33.")


def independent_checks():
    checks = 0
    for t in range(5):
        for w in range(9):
            assert below3(t, w + 1) == len(list(triples(t, w)))
            for m in range(1, 7):
                actual = matrix_rank(m, w, t)
                bound = rank_count(m, w, t)
                assert actual <= bound <= coarse_rank(m, w, t), (m, w, t, actual, bound)
                checks += 1
    print(f"Exact rational matrix checks: {checks} homogeneous cases.")


def third_order_charge():
    """Evaluate all derivative orders by exact division, without using stage caps."""
    cut = 550136790
    jet = 1 + 2 * K * (V - 1)
    challenge = 1 + 2 * K * H

    def incidence(at, r):
        return prod(Fraction(N - K + i, at - K + i) for i in range(1, r + 1))

    def stage(r):
        mixed = (H * jet + (r + 1) * V * challenge) * jet**r
        regular = mixed * Fraction(N - cut + 1, A - cut + 1) * incidence(A, r)
        boundary = (N - cut) * V * jet**r * incidence(cut, r)
        return ceil(regular + boundary)

    assert K <= cut <= A
    costs = [stage(r) for r in range(4)]
    assert costs == [
        5770142511099300,
        3766461174153187917863670062,
        2186638524106776941358969611825214896367,
        1205824699645272682448878564178740209957830426713116,
    ]
    total = H + V * max(costs)
    bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    assert total == 176050406148209811637536270370096070653843242300121251
    assert total * 2**77 <= bls < total * 2**78
    assert N - A == 344548885
    assert (N - K + 1 + N - A) // 2 == 440709899
    print("Absolute exceptional-set bound", total, "BLS bits", (bls // total).bit_length() - 1)


if __name__ == "__main__":
    independent_checks()
    production()
    third_order_charge()
