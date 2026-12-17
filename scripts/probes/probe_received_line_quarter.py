#!/usr/bin/env python3
"""Exact replay of ReceivedLineQuarterSafety, including every residual degree.

The JSON is an untrusted choice certificate; Lean checks its complete numerical
consequences independently. No sampling or floating-point cutoff inference.
"""

import json
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe_integer_quadratic_quarter as old
from probe_fixed_hasse_population import jet_room

N, D, BUDGET = 2**30, 2**28 - 1, 2**31
WITNESS = json.loads((HERE / "received_line_quarter_certificate.json").read_text())


def sub(a, b):
    return max(0, a - b)


def decode(code, p, t, c):
    s, a, r = code // 10000, code // 100 % 100, code % 100
    M, P, V = comb(s + 2, 2), p * comb(r + 2, 2), p * r * (r + 1) * (r + 2) // 3
    gap = sub(
        a * M * t + V * D,
        comb(a + 2, 3) * N + s * (s + 1) * (s + 2) // 3 * D + a * P * (t - c) + c * V,
    )
    return s, a, r, gap


def price(pr, p, l, b, W, m, t, c, jet, levels, discount=True, actual=True):
    """Direct natural-number interpretation of the new Lean definitions."""
    s, a, r, gap = jet
    Wq = old.weight(pr, t, D, p) - 1
    Rq = sub(pr[0] * N, pr[3] * p * c)
    loss = sub((N - D) * (l if actual else pr[1]) + Wq, Rq)
    mass = sub((N - D) * b + W, loss)
    slope = min(b - 1, mass // N)
    E = sub(2 * slope * mass, N * (slope * (slope + 1) + 1)) if discount else 0
    A = sub((2 * b - 2) * W, b * (b - 1) * D)
    G = sub((2 * b - 2) * m, b * (b - 1))
    base = old.fallback(levels, t, W, m, b)
    if not (jet_room(s, a, p, r, c, t - c, gap, N, D, t) and m * (m - 1) <= max(A, b)):
        return base
    height = 2 * sub(A, E) * G + 2 * W * m
    den = (gap - 1) // (comb(s + 2, 2) - p * comb(r + 2, 2)) + 1
    high = (
        G
        + 2 * b * m
        + s * (m * (m - 1) - sub(m, b) * sub(m, b + 1))
        + (a * (G + m) * N + s * height) // den
    )
    low = old.fallback(levels, t, W, s * (s - 1), b) if b <= s * (s - 1) else 0
    return min(base, max(high, low))


def independent_price(pr, p, l, b, W, m, t, c, jet, levels):
    """Supporting-line maximization and exact rational quotients, independently."""
    s, a, r, gap = jet
    cap = pr[0] * t - p * pr[3] * D - 1
    parent_defect = max(0, (N - D) * l + cap - (pr[0] * N - pr[3] * p * c))
    contact = max(0, (N - D) * b + W - parent_defect)
    vertical = max([0] + [2 * z * contact - N * (z * z + z + 1) for z in range(b)])
    coord = max(0, 2 * (b - 1) * W - b * (b - 1) * D)
    scalar = max(0, 2 * (b - 1) * m - b * (b - 1))
    baseline = old.fallback(levels, t, W, m, b)
    M, P = comb(s + 2, 2), p * comb(r + 2, 2)
    if not jet_room(s, a, p, r, c, t - c, gap, N, D, t) or m * (m - 1) > max(coord, b):
        return baseline
    threshold = -(-gap // (M - P))
    height = 2 * max(0, coord - vertical) * scalar + 2 * W * m
    top = (
        scalar
        + 2 * b * m
        + s * (m * (m - 1) - max(0, m - b) * max(0, m - b - 1))
        + int(Fraction(a * (scalar + m) * N + s * height, threshold))
    )
    small = old.fallback(levels, t, W, s * (s - 1), b) if b <= s * (s - 1) else 0
    return min(baseline, max(top, small))


def verify():
    w = WITNESS
    e = w["e"]
    t = N - e
    c = w["c"]
    H = w["H"]
    J = w["J"]
    assert e == 531217287 and H > 0 and c == t - e // H
    assert D < t and N * D < t * t and N + 2 * D < 3 * c
    assert N < -(-(J * c * c) // (c + (J - 1) * D))
    caps = [
        max([old.head_mass(N, e, D, c, j) for j in range(J) if min(j, 6) == p], default=0)
        for p in range(7)
    ]
    assert caps == w["caps"]
    count = 0
    worsts = []
    old_worst = 0
    old_degree_worst = 0
    for p, (pr, co, L, levels, choices) in enumerate(
        zip(w["prims"], w["comps"], w["Ls"], w["levels"], w["jet_codes"])
    ):
        assert L >= H and pr[1] * co[2] + co[1] * pr[2] <= L
        assert 1 <= co[2] < L + 1 and old.lin_gap(N, D, t, co[2], L)
        for sh, env in zip((pr, co), w["envelopes"][p]):
            assert old.room(sh, env, N, D, t, c, p) and old.room(
                sh, env, N, D, t, c, p, closed=True
            )
        assert len(choices) == pr[1] + 1
        base = caps[p] + pr[2]
        rows = []
        assert base <= w["bound"]
        for l in range(pr[1] + 1):
            assert len(choices[l]) == l + 1
            for b in range(1, l + 1):
                W = sub(old.weight(pr, t, D, p) - 1, (l - b) * D)
                jet = decode(choices[l][b], p, t, c)
                val = price(pr, p, l, b, W, co[2], t, c, jet, levels)
                assert val == independent_price(pr, p, l, b, W, co[2], t, c, jet, levels)
                cost = L if b == 1 else max(L, val)
                assert l * cost <= b * (w["bound"] - base), (p, l, b)
                rows.append((base + -(-(l * cost) // b), l, b))
                for discount, actual in [(False, True), (True, False)]:
                    bad = price(pr, p, l, b, W, co[2], t, c, jet, levels, discount, actual)
                    bd = base + -(-(l * (L if b == 1 else max(L, bad))) // b)
                    if not discount:
                        old_worst = max(old_worst, bd)
                    else:
                        old_degree_worst = max(old_degree_worst, bd)
                count += 1
        worst = max(rows)
        worsts.append(worst[0])
        print(f"p={p}: bound={worst[0]}, actual-parent/factor degrees={worst[1:]}")
    char = max((2 * pr[1] - 2) * (old.weight(pr, t, D, p) - 1) for p, pr in enumerate(w["prims"]))
    assert char == w["char"] == 1197894177604
    p2 = N * (2**129 + 13) + 1
    assert p2 > char and p2 // 2**128 == BUDGET
    assert worsts == w["bounds"] and max(worsts) == w["bound"] == 2147374531
    assert old_worst > BUDGET and old_degree_worst > BUDGET
    print(
        f"{count} allocation rows; spare slots={BUDGET - w['bound']}; old-height={old_worst}; old-degree={old_degree_worst}"
    )


def arithmetic_controls():
    # Every adjacent supporting line, including r>b and vanishing mass.
    count = 0
    for b in range(2, 31):
        for r in range(3 * b + 1):
            disc = r * (r - 1) if r <= b else (2 * b - 2) * r - b * (b - 1)
            for z in range(b):
                assert 2 * z * r <= sub(disc, 1) + z * (z + 1) + 1
                count += 1
    # The forbidden endpoint slope fails; it cannot be used even for one extra order.
    for b in range(2, 31):
        r = b + 1
        disc = (2 * b - 2) * r - b * (b - 1)
        assert disc - 1 + b * (b + 1) + 1 < 2 * b * (b + 1)
    # All zero/boundary guards remain fallbacks.
    assert not jet_room(0, 0, 0, 0, 0, 0, 0, N, D, N)
    assert not jet_room(1, 1, 3, 0, 1, 0, 1, 1, 0, 1)
    print(f"{count} saturated-order inequalities; failed slope and jet guards checked")


def boundary_and_written_controls():
    # The first error after this certificate needs one more companion degree.
    # This is a failed parameter recipe, not an upper bound on MCA safety.
    w = WITNESS
    t = N - (w["e"] + 1)
    c = 542524281
    p = 6
    oldco = [46, 80, 1200, 2]
    newco = [46, 80, 1201, 2]
    assert not old.room(oldco, (6, 7692684, 657752, 13948), N, D, t, c, p)
    assert old.room(newco, (6, 7699170, 658310, 13960), N, D, t, c, p)
    pr = [24, 41, 25094, 1]
    l, b = 41, 28
    jet = decode(w["jet_codes"][p][l][b], p, t, c)
    assert jet == (23, 16, 3, 460250447496)
    W = old.weight(pr, t, D, p) - 1 - (l - b) * D
    val = price(pr, p, l, b, W, 1201, t, c, jet, w["levels"][p])
    assert val == 257975255
    next_bound = 1769918224 + 25094 + -(-(41 * val) // 28)
    assert next_bound == 2147692799 > BUDGET
    # Compare precisely with the earlier written graph-height example, not
    # with its newer 536,020,000-error claim, which uses extra geometry.
    t = N - 534425000
    c = t - (1 + 534425000 // 500000)
    b, m, W = 105, 7750, 28857118954
    mass = 55 * N - 3 * c
    z = mass // N
    A = (2 * b - 2) * W - b * (b - 1) * D
    G = (2 * b - 2) * m - b * (b - 1)
    E = max(0, 2 * z * mass - N * (z * (z + 1) + 1))
    improved = 2 * max(0, A - E) * G + 2 * W * m
    proposed = 7750 * 4762450266467
    assert 2 * A * G + 2 * W * m == 9834170407245664120
    assert improved == 181932880251553240
    assert proposed == 36908989565119250 and 4 * proposed < improved < 5 * proposed
    print(
        f"next-error repaired charge={next_bound}; earlier written graph height={proposed}, proved log-height cap={improved}"
    )


if __name__ == "__main__":
    verify()
    arithmetic_controls()
    boundary_and_written_controls()
    print("PASS: exact certificate replay; the universal result is the separate Lean theorem.")
