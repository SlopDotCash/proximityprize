#!/usr/bin/env python3
"""Quarter-rate arithmetic for mca-fourth-filtration.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, prod

from probe_mca_capped_rank import brute
from probe_mca_capped_rank import rank as R
from probe_mca_signed_minor import ac, n
from probe_mca_signed_minor import pop as NJ

if not __debug__:
    raise RuntimeError("Assertions required")
k = n // 4
D = k - 1
A = 485945000
budget = ac.B
g0 = (2180, 115, 49)
g1 = (1790, 82, 26)
g2 = (705, 37, 12)
assert budget == ac.P // 2**128 and n == 2**30


def signed(index, hmax, degs, i):
    m, H = 100000, 100000000
    w, l, v, b = (83500, 23800, 181760, 6) if index == 4 else (75000, 22000, 181100, 4)
    assert H - hmax >= max(v, m + b * i + w)
    u, t = NJ(w, l, v, H)
    vals = []
    for d in degs:
        lo, hi = (max(d, 11) * D, 13 * D) if index == 4 else (max(d, 4) * D, 15 * D // 2)
        for h in (d, hmax):
            p, j = NJ(w - index, l - 1, v - d, H - h)
            B = u - p
            diff = []
            for g in range(b + ceil(F(m, i)) + 1):
                r = m + i * (b - g)
                diff.append(R(r, w, l, H) - R(r - g, w - index, l - 1, H - h))
            assert diff[-1] == 0 and B > 0
            ends = []
            for x in sorted(
                {lo, hi} | ({D + 3 * A} if lo < D + 3 * A < hi and index == 5 else set())
            ):
                eta = min(A - D, F(x - 4 * D, 3)) if index == 5 else A - D
                M = (m + b * i) * A - i * (x + eta)
                assert M > 0 and M.denominator == 1
                ends.append((B * M + p * x - D * (t - j) - n * max(diff)) // (m * B))
            print("signed", index, d, h, diff.index(max(diff)), ends)
            vals += ends
    assert min(vals) > 0
    l0 = (hmax, max(max(degs), index + 3), index)
    return ceil(4 * k**3 * mix(l0, l0, (H, v, w)))


def profiles():
    short = [
        (225, 9, 3, 9),
        (145, 21, 3, 21),
        (225, 4, 4, 4),
        (210, 7, 4, 7),
        (205, 8, 4, 8),
        (200, 9, 4, 9),
        (193, 10, 4, 10),
    ]
    tall = [(2, 2, 5, F(15, 2)), (10, 10, 4, 13)]
    rows = [
        ("primary", 64, 49, 14, 2180, []),
        ("large", 64, 49, 14, 2800, [(10, 10, 30, 10)]),
        ("huge", 64, 49, 14, 2265, [(14, 14, 40, 14)]),
        ("bridge", 70, 54, 14, 2320, [(1791, 1, 3, 4), (83, 83, 3, 83), (9, 9, 27, 9)]),
        ("early", 119, 96, 26, 3475, [(706, 1, 3, 4), (38, 38, 3, 38), (5, 5, 13, 5)]),
        ("mid", 1500, 1170, 345, 140000, [(2, 2, 6, 4)]),
        ("short", 48000, 39296, 10528, 688000, short),
        ("tall", 12000, 9288, 2722, 16000000, tall),
    ]
    u = {}
    for name, m, w, l, h, checks in rows:
        v = (m * A - 1) // D
        u[name] = (h, v, w)
        U, T = NJ(w, l, v, h)
        f = ac.tables(w)[1]

        def N(h, v, w, l, f=f):
            return f(h, v, w) - f(h - l - 1, v - l - 1, w - 3 * l - 3)

        assert N(h, v, w, l) == U
        rank = R(m, w, l, h, v)
        if m <= 70:
            assert rank == brute(m, w, l, h, v)
        S = m * A * U - D * T - n * rank
        vals = []
        for x, y, z, r in checks:
            eta = A - D
            cost = 0
            for j in range(1, min(l, w // z) + 1):
                vb = min(v - j * y, (m * A - 1 - j * r * D - (j - 1) * eta) // D)
                cost += eta * N(h - j * x, vb, w - j * z, l - j)
            vals.append(S - cost)
        print(name, v, rank, S, vals)
        assert min(vals + [S]) > 0
    return u, short, tall


def vol(a, b, c):
    return 3 * c * c * (2 * a * b - b * b - a * c) + F(7 * c**4, 8)


def mix(body, g, u, agreements=A):
    a, b, w = body
    c = w + 2
    assert a > b > c >= 5 and 7 * a < k and k * a >= n - agreements + 1
    # P5 Hessian times 216
    aa, ab, ac = 0, 720 * c**3, 2160 * b * c * c - 1320 * c**3
    bb, bc, cc = (
        -720 * c**3,
        2160 * (a - b) * c * c,
        2160 * (2 * a * b - b * b) * c - 3960 * a * c * c + 1700 * c**3,
    )
    co = [sum(i * j for i, j in zip(row, u)) for row in [(aa, ab, ac), (ab, bb, bc), (ac, bc, cc)]]
    assert min(co) > 0
    return F(sum(i * j for i, j in zip(co, g)), 4320)


def prefix(j, u):
    """Use j = -1 without a reservation, or the index of the removed large factor (0 if absent)."""
    a, b, _ = g0
    c = 54
    theta = F(k * n, A)
    B1 = 2 * theta + 1
    B2 = 3 * theta**2 + B1
    p0 = 2 * a * b - b * b
    p1 = 3 * c * (p0 - a * c) + c**3
    e = ceil(24 * a + vol(a, b, c) * (4 * k**3 + 2 * B2) + p1 * B2 + p0 * B1)
    if j < 0:
        f = mix(g0, g0, (2800, 126, 54))
        later = mix(g1, g1, u["early"]) + mix(g2, g2, u["mid"])
    else:
        b0 = (1790, 82, min(26, 49 - j))
        f = mix(b0, b0, (b0[0] - 1, b0[1] - 1, b0[2] - 3))
        if j:
            t = (g0[0] - 180, g0[1] - 10, j)
            f += mix(t, t, u["large" if j < 40 else "huge"])
        later = 0
        if j <= 42:
            x, y, z = [(h - 180, d - 10, min(w - 4, 45 - j)) for h, d, w in (g0, g1, g2)]
            f += mix((*x[:2], min(x[2], 29)), x, u["bridge"])
            later = mix(y, y, u["early"]) + mix(z, z, u["mid"])
    return e + ceil(f * (4 * k**3 + 2 * B2)) + ceil(4 * k**3 * later)


@cache
def jet(a, b):
    """Count choices of Z, sloping and positive factors, then their simple zeros."""
    z = 0
    for choices in product(range(3), repeat=4):
        if choices.count(0) > 1 or choices.count(2) < 2:
            continue

        ways = prod(
            (a - b, (b - 1, b - 3, b - 2, b - 2)[i], (1, 2, 1, 1)[i])[j]
            for i, j in enumerate(choices)
        )
        z += ways * (2 ** (choices.count(2) - 1) - 1) * (1 if choices[0] == 2 else 2)
    assert (k + 4 - ceil(F(k - 1, 3))) * a >= n - A + 1
    r = ceil(vol(a, b, 2) * (k + 4) ** 4 - F(z * (k - 1) ** 4, 6))
    print("discount", a, b, z, vol(a, b, 2), r)
    return r


def audit():
    print("A", A, "first failure >=", n - A + 1)
    u, short, tall = profiles()
    assert g0 == u["primary"]
    assert max(v[0] for key, v in u.items() if key in ("large", "huge", "bridge")) <= 2800
    assert all(
        x <= y for g, key in [(g0, "bridge"), (g1, "early"), (g2, "mid")] for x, y in zip(g, u[key])
    )
    assert all(g0[0] <= u[name][0] for name in ("large", "huge"))
    assert ac.P > max(64 * A, 100000000, (100000 + 6 * 4529) * A)
    assert all(k * x[0] >= n - A + 1 for x in (g0, g1, g2))
    pref = [prefix(-1, u)]
    cases = [(prefix(j, u), j) for j in [0, *range(30, 46)]]
    print("reserved", max(cases))
    pref.append(max(cases)[0])
    print("prefix", pref)
    h4 = 192
    last = {name: ceil(4 * k**3 * mix(g2, g2, u[name])) for name in ("short", "tall")}
    last["s4"] = max(signed(4, h4, [10, 11], 4529), signed(4, h4, [12], 4400))
    last["s5"] = signed(5, 705, range(2, 8), 4302)
    print("other prices", last)
    best = [(max(last.values()),)] * len(pref)
    counts = {}
    total = 0
    for w in range(3, 6):
        for d in range(ceil(F(w, 3)), g2[1] + 1):
            for h in range(d, g2[0] + 1):
                total += 1
                lo = max(d, 4) * D
                hi = 64 * A - 1
                intervals = []
                for x, y, z, r in short + tall:
                    if h >= x and d >= y and w >= z:
                        intervals.append((ceil(r * D), hi))
                if w == 4 and h <= h4 and 10 <= d <= 12:
                    intervals.append((max(11, d) * D, 13 * D))
                if w == 5 and d <= 7:
                    intervals.append((lo, 15 * D // 2))
                for s, t in sorted(intervals):
                    if s <= lo:
                        lo = max(lo, t + 1)
                if lo > hi:
                    continue
                assert w <= 4
                group = int(w == 4 and h >= 180 and d == 10)
                if w == 4 and d >= 8:
                    a = ({8: 203, 9: 198, 10: 191 if group else 178})[d]
                    assert h <= a + 1
                    cost = jet(a, d - 1)
                    key = group, d
                else:
                    a = max(h - 1, 3, ceil(F(n - A + 1, k)))
                    b = max(d - 1, 2)
                    cost = ceil(vol(a, b, w - 2) * (k + 4) ** 4)
                    key = group, "direct"
                counts[key] = counts.get(key, 0) + 1
                best[group] = max(best[group], (cost, h, d, w))
    print("traversal", total, counts, best)
    for t, f in zip(best, pref):
        print("bill and slack", t[0] + f, budget - t[0] - f)
        assert t[0] + f <= budget


if __name__ == "__main__":
    audit()
