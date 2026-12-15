#!/usr/bin/env python3
"""Exact arithmetic for the quarter-rate Grand MCA bound in mca-quarter-minor.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil

from probe_mca_capped_rank import brute, hc, rank, source
from probe_mca_signed_minor import ac, n, pop

if not __debug__:
    raise RuntimeError("This certificate requires assertions.")

k = n // 4
D = k - 1
A = 486355700
gamma = A - D
Q = D + 5 * A + 18160000
# Each multiplier is eight. Only ordinary evaluations, no derivative rows.
sets = [
    ("low", 158, 158, 10000000, 8623928, 2335801, 18113952, 18118000, 59496, 10 * D, Q),
    ("medium", 159, 175, 10000000, 8550000, 2335500, 18134000, 60000000, 196200, 10 * D, Q),
    ("high", 158, 175, 10000000, 8349746, 2381193, 18176007, 10000000000, 450273, Q, 11 * D),
]


def exact(row):
    name, a, b, m, W, L, V, H, i, lo, hi = row
    m, W, L, V, H, i = [x * 8 for x in (m, W, L, V, H, i)]
    assert (
        H - 175 >= V and (a == b or H - 175 >= m + 6 * i + W) and m * A + i * (D + 5 * A - hi) > 0
    )
    N, J = pop(W, L, V, H)
    # Clear the third derivative using the separant and pay one Hilbert difference.
    x, y, z = H + 174 * L, V + 9 * L, W + L
    price = (48 * x + 990 * y + 7594 * z) * (k + 4) ** 3
    for h in sorted({a, b}):
        P, U = pop(W - 4, L - 1, V - 10, H - h)
        dim = N - P
        costs = []
        for g in range((m + 6 * i - 1) // i + 2):
            r = m + (6 - g) * i
            costs.append(rank(r, W, L, H) - rank(r - g, W - 4, L - 1, H - h))
        assert costs[-1] == 0

        def margin(delta, P=P, U=U, dim=dim, costs=costs):
            return (
                dim * (m * A + i * (D + 5 * A - delta)) + P * delta - D * (J - U) - n * max(costs)
            )

        assert min(margin(lo), margin(hi)) > 0
        if h == 158:
            assert min(margin(10 * D), margin(11 * D)) < 0
        print(
            name,
            h,
            "orders",
            len(costs),
            "worst",
            costs.index(max(costs)),
            "min margin",
            min(margin(lo), margin(hi)),
            "price",
            price,
        )
    return price


def strip_margin(A, m, w, ell, h, corners, debit_cap=None):
    """Minimum surplus over the indicated lower bounds on the product."""
    cap = ell if debit_cap is None else debit_cap
    v = (m * A - 1) // D
    s = source(D, w, ell, m * A, h) - n * rank(m, w, ell, h, v)
    p = ac.tables(w)[1]
    out = []
    for x, y, z, r, *q in corners:
        eta = q[0] if q else A - D
        debit = 0
        for j in range(1, min(w // z, cap) + 1):
            a = h - j * x
            b = min(v - j * y, (m * A - 1 - j * r * D - (j - 1) * eta) // D)
            c = w - j * z
            t = cap - j + 1
            debit += eta * (p(a, b, c) - p(a - t, b - t, c - 3 * t))
        out.append((s - debit, (x, y, z, r)))
    return min(out)


assert __debug__ and n == 2**30 and k == n // 4
g0 = (2016, 108, 46)
g1 = (1440, 68, 21)
g2 = (660, 36, 11)
profiles = [
    ("primary", 60, 46, 12, 2016, []),
    ("large32", 61, 47, 13, 2200, [(11, 11, 32, 11)]),
    ("large35", 60, 46, 12, 2200, [(12, 12, 35, 12)]),
    ("bridge", 70, 54, 14, 2300, [(1441, 1, 3, 4), (69, 69, 3, 69), (8, 8, 22, 8)]),
    ("early", 119, 92, 30, 3500, [(661, 1, 3, 4), (37, 37, 3, 37), (4, 4, 12, 4)]),
    ("mid", 900, 702, 234, 54000, [(2, 2, 6, 4)]),
    (
        "short",
        12000,
        9870,
        2700,
        192000,
        [
            (229, 9, 3, 9),
            (155, 23, 3, 23),
            (227, 4, 4, 4),
            (191, 8, 4, 8),
            (175, 9, 4, 9),
            (169, 9, 4, 10),
        ],
    ),
    (
        "tall",
        6000,
        4710,
        1290,
        8000000,
        [(2, 2, 5, 6), (2, 2, 5, 4, 2 * D // 3), (11, 11, 4, 11), (146, 10, 4, 11)],
    ),
]
u = {name: (h, (m * A - 1) // D, w) for name, m, w, ell, h, _ in profiles}


def strips():
    for name, m, w, ell, h, corners in profiles:
        v = u[name][1]
        R = rank(m, w, ell, h, v)
        if m <= 70:
            assert R == brute(m, w, ell, h, v)
        s = source(D, w, ell, m * A, h) - n * R
        assert h > v > w and s > 0
        loss = strip_margin(A, m, w, ell, h, corners) if corners else (s, None)
        print(name, m, w, ell, h, v, "surplus", s, "min", loss)
        assert loss[0] > 0
        if name == "short":
            assert (
                strip_margin(A, m, w, ell, h, [(175, 9, 4, 9)], 3290)[0]
                == -18013475797696628216141196900
            )
        if name == "tall":
            assert (
                strip_margin(A, m, w, ell, h, [(11, 11, 4, 11)], 1570)[0]
                == -42934718809781562484620207008
            )
    assert u["primary"] == g0
    for rule in ["large32", "large35", "bridge"]:
        assert all(a <= b for a, b in zip(g0, u[rule]))


def mixed(body0, g, aux):
    h, v, w = body0
    assert h > v > w + 2 >= 5 and k * h > n - A and 7 * h < k
    body = h, v, w + 2
    c = [F(hc.mixed5(body, r, aux), 4320) for r in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    assert min(c) > 0
    return sum(x * y for x, y in zip(c, g))


def fixed(j):
    # j=-1 no reservation, 0 reserved with no large, else reserved with index j.
    h, v, w = g0
    w += 2
    t = F(k * n, A)
    B1 = 2 * t + 1
    B2 = B1 + 3 * t * t
    p0 = 2 * h * v - v * v
    p1 = 3 * w * (p0 - h * w) + w**3
    p2 = 3 * w * w * (p0 - h * w) + 7 * w**4 // 8
    base = ceil(24 * h + p2 * (4 * k**3 + 2 * B2) + p1 * B2 + p0 * B1)
    if j == -1:
        first = mixed(g0, g0, u["bridge"])
        early = mixed(g1, g1, u["early"])
        mid = mixed(g2, g2, u["mid"])
    else:
        assert j == 0 or 32 <= j <= 42

        def rest(g, r):
            return (g[0] - 154, g[1] - 10, min(g[2] - 4, r))

        bound = (*g1[:2], min(g1[2], 46 - j))
        first = mixed(bound, bound, (bound[0] - 1, bound[1] - 1, bound[2] - 3))
        if j:
            b = rest(g0, j)
            first += mixed(b, b, u["large35" if j >= 35 else "large32"])
        early = mid = 0
        if j <= 39:
            x, y, z = [rest(g, 42 - j) for g in (g0, g1, g2)]
            first += mixed((*x[:2], min(31, x[2])), x, u["bridge"])
            early = mixed(y, y, u["early"])
            mid = mixed(z, z, u["mid"])
    bill = base + ceil(first * (4 * k**3 + 2 * B2)) + ceil(4 * k**3 * (early + mid))
    print("prefix", j, base, first, early, mid, bill)
    return bill


def ledger():
    last = {r: ceil(4 * k**3 * mixed(g2, g2, u[r])) for r in ["short", "tall"]}
    last["nine"] = ac.adaptive(
        k, A, (660, 36, 12), (169, 175, 9, 4, 9 * D, 10 * D, 3000, 2520, 12000, 42, 5)
    )
    print("late alternatives", last)
    cuts = profiles[-1][-1] + profiles[-2][-1]
    ans = [(max(last.values()),)] * 2
    count = [0, 0]
    direct = [0, 0]
    for w in range(3, 6):
        for d in range((w + 2) // 3, 37):
            for h in range(d, 661):
                flag = int(w == 4 and d >= 10 and h >= 154)
                count[flag] += 1
                intervals = [
                    (r * D, 4 * D + 3 * q[0] + 2 if q else ac.P)
                    for x, y, z, r, *q in cuts
                    if h >= x and d >= y and w >= z
                ]
                if w == 4 and 169 <= h <= 175 and d <= 9:
                    intervals.append((9 * D, 10 * D))
                if w == 4 and 158 <= h <= 175 and d == 10:
                    assert flag
                    intervals.append((10 * D, 11 * D))
                v = max(4, d) * D
                for lo, r in sorted(intervals):
                    if lo <= v:
                        v = max(v, r + 1)
                if v <= ac.P:
                    assert w <= 4
                    direct[flag] += 1
                    ans[flag] = max(ans[flag], (ac.cost(k, A, h, d, w), h, d, w))
    print("coverage", count, direct, ans)
    prefixes = [fixed(-1), max(fixed(j) for j in [0, *range(32, 43)])]
    prices = [exact(r) for r in sets]
    assert max(prices) < ans[1][0]
    assert count == [54381, 13689] and direct == [12688, 4]
    for f in range(2):
        total = prefixes[f] + ans[f][0]
        print("total", f, prefixes[f], ans[f], total, "spare", ac.B - total)
        assert total <= ac.B
    print("PASS", A, n - A, n - A + 1)


if __name__ == "__main__":
    strips()
    ledger()
