#!/usr/bin/env python3
"""Exact replay of IntegerQuadraticQuarterSafety; no floating point or field sampling.

Direct finite sums are compared with independent closed row/column formulas.
Two price implementations check every allocation, in opposite orders.
The production theorem is proved in Lean independently of this program.
"""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "p2_written_floors"))
from mirror import rows, cols, head_mass, j_bound, lin_gap, weight, shape_ok
from probe_fixed_hasse_population import all_degree_price

N, D, BUDGET = 2**30, 2**28 - 1, 2**31
WINDOW = {
    "H": 11044138,
    "J": 41,
    "Ls": [11044138, 11044138, 11044138, 11044138, 11044138, 11044138, 11044138],
    "bound": 2147094040,
    "bounds": [957592457, 1345964027, 1751117748, 2147094040, 2043744928, 2124001549, 2109538864],
    "c": 543623157,
    "caps": [0, 530118621, 1060237242, 1570099260, 1556594770, 1699539760, 1738270592],
    "char": 826307270004,
    "comps": [
        [38, 76, 1106, 0],
        [38, 74, 1052, 2],
        [38, 72, 1000, 2],
        [38, 70, 948, 2],
        [39, 71, 898, 2],
        [40, 71, 850, 2],
        [40, 68, 803, 2],
    ],
    "e": 530118620,
    "envelopes": [
        [[6, 58524060, 0, 0], [6, 4866888, 0, 0]],
        [[6, 54289200, 5299241, 129221], [6, 4626804, 477832, 12196]],
        [[6, 50264760, 4906380, 119640], [6, 4395612, 453816, 11580]],
        [[6, 46448226, 4533822, 110556], [6, 4164468, 429864, 10980]],
        [[6, 42826988, 4180323, 101935], [6, 4148104, 417114, 10376]],
        [[6, 39404850, 3846272, 93790], [6, 4123200, 404236, 9812]],
        [[6, 36167916, 3530290, 86084], [6, 3892008, 381434, 9256]],
    ],
    "jets": [
        [1, 1, 0, 20256878],
        [32, 23, 8, 1266083383447],
        [31, 22, 8, 1080215810908],
        [28, 20, 8, 698128298900],
        [27, 19, 6, 680422274084],
        [24, 17, 4, 512160408319],
        [23, 16, 3, 465392388456],
    ],
    "levels": [
        [[33, 24], [32, 23], [16, 11], [8, 6], [4, 3], [2, 2], [1, 1]],
        [[32, 23], [31, 22], [15, 11], [7, 5], [3, 2], [1, 1]],
        [[31, 22], [30, 21], [15, 11], [7, 5], [3, 2], [1, 1]],
        [[30, 21], [18, 13], [10, 7], [6, 4], [3, 2], [1, 1]],
        [[30, 21], [29, 21], [14, 10], [7, 5], [3, 2], [1, 1]],
        [[29, 21], [17, 12], [10, 7], [6, 4], [3, 2], [1, 1]],
        [[29, 21], [28, 20], [14, 10], [7, 5], [3, 2], [1, 1]],
    ],
    "prims": [
        [20, 39, 46453, 0],
        [20, 38, 43092, 1],
        [20, 37, 39898, 1],
        [20, 36, 36869, 1],
        [20, 35, 33995, 1],
        [20, 34, 31279, 1],
        [20, 33, 28710, 1],
    ],
}


def floor_ratio(a, b):
    return int(Fraction(a, b)) if b else 0


def closed_rows(s, r):
    assert r <= s + 1
    value = r * (r + 1) * (3 * s + 4 - r)
    assert value % 6 == 0
    return value // 6


def closed_cols(s, v, d, w):
    if not w:
        return 0
    j = min(s, v, (w - 1) // d) if d else min(s, v)
    s1, s2 = j * (j + 1) // 2, j * (j + 1) * (2 * j + 1) // 6
    return (s + 1) * w * (j + 1) - ((s + 1) * d + w) * s1 + d * s2


def envelope(s, r, u, p, a):
    return (
        6,
        6 * closed_rows(s, r) + u**3 * p * a * (a + 1),
        u * (-3 * r * r + 6 * (s + 1) * r + 3 * s + 4) + u**3 * ((2 * a + 1) * p + a * (a + 1)),
        3 * u * u * (s + 1 - r) + u**3 * (p + 2 * a + 1),
    )


def room(sh, E, n, d, t, c, p, closed=False):
    r, b, s, u = sh
    scale, offset, slope, pair = E
    R, C = (closed_rows, closed_cols) if closed else (rows, cols)
    w = weight(sh, t, d, p)
    return (
        w > 0
        and u * p <= r <= s + 1
        and scale > 0
        and all(scale * R(s, r - u * m) + slope * m <= offset + pair * m * m for m in range(p + 1))
        and n * offset + pair * (p * c + p * (p - 1) * d) < scale * C(s, b, d, w) + slope * p * c
    )


def geometric_data(W, m, b):
    A = max(0, (2 * b - 2) * W - b * (b - 1) * D)
    G = max(0, (2 * b - 2) * m - b * (b - 1))
    return A, G, 2 * A * G + 2 * W * m, (G + m) * N, G + 2 * b * m


def fallback(levels, t, W, m, b):
    """Independent stack evaluation using exact rational quotients."""
    A, G, height, loss, exception = geometric_data(W, m, b)
    if not levels:
        return exception + floor_ratio(
            2 * t * loss + N * (2 * height + m * N), max(0, t * t - N * D)
        )
    s, a = levels[0]
    if W < b * D or m < b:
        return 0
    gap = a * comb(s + 2, 2) * t - comb(a + 2, 3) * N - s * (s + 1) * (s + 2) // 3 * D
    if not (s > 0 and s * (s - 1) < m and a <= s and gap > 0 and m * (m - 1) <= max(A, b)):
        return fallback(levels[1:], t, W, m, b)
    polar = s * (m * (m - 1) - max(0, m - b) * max(0, m - b - 1))
    high = exception + polar + floor_ratio(comb(s + 2, 2) * (a * loss + s * height), gap)
    low = fallback(levels[1:], t, W, s * (s - 1), b) if b <= s * (s - 1) else 0
    return max(low, high)


def independent_price(jet, p, c, t, W, m, b, levels):
    s, a, r, gap = jet
    M, P = comb(s + 2, 2), p * comb(r + 2, 2)
    V = p * r * (r + 1) * (r + 2) // 3
    allowed = (
        a <= s
        and p * (r + 1) <= s + 1
        and P < M
        and gap > 0
        and comb(a + 2, 3) * N + s * (s + 1) * (s + 2) // 3 * D + a * P * (t - c) + c * V + gap
        <= a * M * t + V * D
    )
    A, G, height, loss, exception = geometric_data(W, m, b)
    base = fallback(levels, t, W, m, b)
    if not (allowed and m * (m - 1) <= max(A, b)):
        return base
    threshold = -(-gap // (M - P))
    high = (
        exception
        + s * (m * (m - 1) - max(0, m - b) * max(0, m - b - 1))
        + floor_ratio(a * loss + s * height, threshold)
    )
    low = fallback(levels, t, W, s * (s - 1), b) if b <= s * (s - 1) else 0
    return min(base, max(high, low))


old_head_mass = head_mass


def integer_union(c, d, j, a):
    den = a * (a + 1)
    return (max(0, 2 * a * j * c - j * (j - 1) * d) + den - 1) // den if den else 0


def head_mass(n, e, d, c, j):
    old = old_head_mass(n, e, d, c, j)
    return old if j < 3 else min(old, max(0, j * n - (j - 1) * integer_union(c, d, j, j // 2)))


def integer_controls():
    # Exhaust every occupancy vector through six sites, including empty unions.
    tested = 0
    for owns in product(range(5), repeat=6):
        M = sum(owns)
        Q = sum(m * m for m in owns)
        U = sum(m > 0 for m in owns)
        for a in range(1, 6):
            assert 2 * a * M <= a * (a + 1) * U + Q - M
            lower = max(0, 2 * a * M - (Q - M))
            assert -(-lower // (a * (a + 1))) <= U
            tested += 1
    # Sharp occupancy-2/3 model for the production four-head union.
    c = WINDOW["c"]
    u = integer_union(c, D, 4, 2)
    assert u == 912790842
    # Integer rounding is essential; continuous CS is strictly weaker.
    cs = -(-(4 * c * c) // (c + 3 * D))
    assert cs == 876327880 and u - cs == 36462962
    assert head_mass(N, WINDOW["e"], D, c, 4) == 1556594770
    print(f"{tested} integer union controls; exact four-head union saving {u - cs}")


def verify_window():
    w = WINDOW
    t, c, e, H, J = N - w["e"], w["c"], w["e"], w["H"], w["J"]
    assert H > 0 and c == t - e // H and N + 2 * D < 3 * c and N * D < t * t
    assert J == j_bound(N, D, c) == 41
    caps = [max(head_mass(N, e, D, c, j) for j in range(J) if min(j, 6) == p) for p in range(7)]
    assert caps == w["caps"]
    count, maxima = 0, []
    for p in range(7):
        pr, co, L = w["prims"][p], w["comps"][p], w["Ls"][p]
        for sh, E in zip((pr, co), w["envelopes"][p]):
            assert room(sh, E, N, D, t, c, p) and room(sh, E, N, D, t, c, p, closed=True)
            assert E == list(envelope(sh[2], sh[0], sh[3], p, [0, 0, 0, 1, 1, 2, 2][p]))
            assert rows(sh[2], sh[0]) == closed_rows(sh[2], sh[0])
            assert cols(sh[2], sh[1], D, weight(sh, t, D, p)) == closed_cols(
                sh[2], sh[1], D, weight(sh, t, D, p)
            )
        assert H <= L and pr[1] * co[2] + co[1] * pr[2] <= L
        assert 1 <= co[2] < L + 1 and lin_gap(N, D, t, co[2], L)
        W0, base = weight(pr, t, D, p) - 1, caps[p] + pr[2]
        values = {}
        for l in range(1, pr[1] + 1):
            for b in range(1, l + 1):
                price = all_degree_price(
                    w["jets"][p],
                    p,
                    c,
                    t - c,
                    N,
                    D,
                    t,
                    max(0, W0 - (l - b) * D),
                    co[2],
                    b,
                    w["levels"][p],
                )
                cost = L if b == 1 else max(L, price)
                assert l * cost <= b * (w["bound"] - base)
                values[l, b] = base - (-(l * cost) // b)
                count += 1
        for l in range(pr[1], 0, -1):
            for b in range(l, 0, -1):
                price = independent_price(
                    w["jets"][p], p, c, t, max(0, W0 - (l - b) * D), co[2], b, w["levels"][p]
                )
                cost = L if b == 1 else max(L, price)
                assert values[l, b] == base - (-(l * cost) // b)
        worst = max((value, l, b) for (l, b), value in values.items())
        assert worst[0] == w["bounds"][p]
        maxima.append(worst)
        print(f"p={p}: {worst}")
    assert count == 4676 and max(x[0] for x in maxima) == w["bound"] == 2147094040
    assert (
        max((2 * pr[1] - 2) * (weight(pr, t, D, p) - 1) for p, pr in enumerate(w["prims"]))
        == w["char"]
    )
    print(f"{count} allocations agree in both implementations; slack={BUDGET - w['bound']}")


def small_controls():
    count = 0
    for s in range(25):
        for r in range(s + 2):
            assert rows(s, r) == closed_rows(s, r)
    for s, v, d, w in product(range(9), range(10), range(4), range(16)):
        assert cols(s, v, d, w) == closed_cols(s, v, d, w)
    for p in range(1, 9):
        for u in range(1, 4):
            r, s = p * u + 2, p * u + 7
            for a in range(p + 1):
                sc, z, v, q = envelope(s, r, u, p, a)
                for m in range(p + 1):
                    defect = z + q * m * m - sc * rows(s, r - u * m) - v * m
                    assert defect == u**3 * (p - m) * (m - a) * (m - a - 1) >= 0
                    count += 1
    # Exhaustive ownership vectors: summed local bounds agree with exact moments.
    for owns in product(range(5), repeat=6):
        sc, z, v, q = envelope(12, 9, 2, 4, 1)
        lhs = sc * sum(rows(12, 9 - 2 * m) for m in owns) + v * sum(owns)
        rhs = 6 * z + q * sum(m * m for m in owns)
        assert lhs <= rhs
    print(
        f"{count} exact cubic defects; 15,625 ownership vectors; independent row/column controls pass"
    )


if __name__ == "__main__":
    small_controls()
    verify_window()
    integer_controls()
