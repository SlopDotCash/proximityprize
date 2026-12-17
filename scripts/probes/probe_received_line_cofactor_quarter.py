#!/usr/bin/env python3
"""Exact replay of ReceivedLineCofactorQuarterSafety, including every residual degree.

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
from probe_received_line_quarter import price as previous_price

N, D, BUDGET = 2**30, 2**28 - 1, 2**31
WITNESS = json.loads((HERE / "received_line_cofactor_certificate.json").read_text())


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
    loss = sub(Wq + (N - t) * (l if actual else pr[1]), Rq) + (t - D) * b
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
    parent_defect = max(0, cap + (N - t) * l - (pr[0] * N - pr[3] * p * c))
    contact = max(0, W + (N - t) * b - parent_defect)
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
    e, c, H, J = (w[k] for k in ("e", "c", "H", "J"))
    t = N - e
    assert e == 531621873 and H > 0 and c == t - e // H
    assert D < t and N * D < t * t and N + 2 * D < 3 * c
    assert N < -(-(J * c * c) // (c + (J - 1) * D))
    caps = [
        max([old.head_mass(N, e, D, c, j) for j in range(J) if min(j, 6) == p], default=0)
        for p in range(7)
    ]
    assert caps == w["caps"]
    count, previous, negative = 0, 0, 0
    worsts = []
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
        assert base <= w["bound"]
        rows = []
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
                prev = previous_price(pr, p, l, b, W, co[2], t, c, jet, levels)
                previous = max(previous, base + -(-(l * (L if b == 1 else max(L, prev))) // b))
                negative += old.weight(pr, t, D, p) - 1 + (N - t) * l < pr[0] * N - pr[3] * p * c
                count += 1
        # Reverse traversal independently checks each maximum's ownership.
        worst = max(reversed(rows))
        worsts.append(worst[0])
        print(f"p={p}: bound={worst[0]}, parent/factor={worst[1:]}")
    char = max((2 * pr[1] - 2) * (old.weight(pr, t, D, p) - 1) for p, pr in enumerate(w["prims"]))
    assert char == w["char"] == 1409511872500
    p2 = N * (2**129 + 13) + 1
    assert p2 > char and p2 // 2**128 == BUDGET
    assert worsts == w["bounds"] and max(worsts) == w["bound"] == 2147483620
    assert previous > BUDGET and negative > 0
    print(
        f"{count} exact allocation rows; {negative} rows with negative untruncated defect; slack={BUDGET - w['bound']}; previous-contact charge={previous}"
    )


def boundary_control():
    # The binding p=6 row keeps both surfaces; other branches can require
    # repaired scalar degrees. This proves only a failure of this recipe.
    w = WITNESS
    e, p, l, b = w["e"] + 1, 6, 45, 28
    t, c = N - e, w["c"] - 1
    pr, co = w["prims"][p], w["comps"][p]
    for sh, env in zip((pr, co), w["envelopes"][p]):
        assert old.room(sh, env, N, D, t, c, p, closed=True)
    cap = max(old.head_mass(N, e, D, c, j) for j in range(w["J"]) if min(j, 6) == p)
    W = sub(old.weight(pr, t, D, p) - 1, (l - b) * D)
    jet = decode(w["jet_codes"][p][l][b], p, t, c)
    val = price(pr, p, l, b, W, co[2], t, c, jet, w["levels"][p])
    assert val == independent_price(pr, p, l, b, W, co[2], t, c, jet, w["levels"][p])
    charge = cap + pr[2] + -(-(l * max(w["Ls"][p], val)) // b)
    assert charge == 2147483652 > BUDGET
    print(f"next-error binding recipe charge={charge}; exceeds budget by {charge - BUDGET}")


if __name__ == "__main__":
    verify()
    boundary_control()
    print("PASS: exact numerical replay; the universal MCA result is proved separately in Lean")
