#!/usr/bin/env python3
"""Exact scalar-height split at rate 1/8 for mca-eighth-minor.md.

Run python3 -B scripts/probes/probe_mca_eighth_minor.py from the checkout.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F

from probe_mca_signed_minor import ac, boxes, c, n, pop, profiles, signed8

if not __debug__:
    raise RuntimeError("requires assertions")

k = n // 8
D = k - 1
A = 322265000
Q = D + 4 * A + 24000000
assert 10 * D < Q < 11 * D and 4 * D < D + 3 * A < 9 * D


# w,a,h endpoints,d endpoints,delta endpoints,m,W,L,V,H,i,b
def original(j):
    w, a, x, y, u, v, l, r, *z = signed8[j - 1]
    return (w, a, x, y, u, v, l * D, r * D, *z)


rows = {
    "E1": original(1),
    "E2a": (
        6,
        1,
        235,
        245,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        58740,
        5,
    ),
    "E2b": (
        6,
        1,
        245,
        275,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        55500,
        5,
    ),
    "E2c": (
        6,
        1,
        275,
        560,
        10,
        10,
        10 * D,
        Q,
        10000000,
        10541200,
        2540570,
        23999000,
        24000000,
        48000,
        5,
    ),
    "E2d": (
        6,
        1,
        235,
        560,
        10,
        10,
        Q,
        13 * D,
        1000000,
        888400,
        245040,
        2432850,
        130000000000,
        39980,
        5,
    ),
    "E3": (
        6,
        1,
        2,
        560,
        11,
        12,
        11 * D,
        13 * D,
        1000000,
        889890,
        245270,
        2385110,
        104000000000,
        40025,
        5,
    ),
    "E4a": (
        5,
        1,
        283,
        305,
        15,
        15,
        15 * D,
        16 * D,
        10000000,
        10540000,
        2540000,
        23999000,
        24000000,
        49000,
        7,
    ),
    "E4b": (
        5,
        1,
        305,
        325,
        14,
        15,
        14 * D,
        16 * D,
        10000000,
        10540000,
        2540000,
        23999000,
        24000000,
        47000,
        7,
    ),
    "E5": (5, 1, 2, 325, 14, 17, 16 * D, 18 * D, *original(5)[8:]),
    "E6": original(6),
    "Q1": (6, 2, 2, 560, 2, 9, 4 * D, 13 * D, 50000, 42942, 6620, 120301, 150000000, 1776, 4),
    "Q2": (6, 2, 2, 560, 10, 12, 10 * D, 13 * D, 50000, 45142, 6808, 121147, 150000000, 1735, 5),
}
early, middle, peel, tall, _, short = profiles(8)[1:]
pr = [
    ((67, 64, 3400, 16), []),
    early,
    middle,
    peel,
    ((12000, 11490, 20000000, 2959), tall[1]),
    (short[0], short[1][1:]),
]


def test(name, row, A=A):
    w, a, x, y, u, v, lo, hi, m, W, L, V, H, i, b = row
    assert b != 4 or i % 3 == 0
    assert H - y >= max(V, m + i * b + W) and max(H, (m + i * b) * A) < ac.P and w >= 3 * a
    fee = c.mixed(k, A, (y, max(v, w + 3), w), (H, V, W), a == 1)
    N, J = pop(W, L, V, H)
    vals = []
    for h in (x, y):
        loc = []
        for g in range((m + i - 1) // i + b + 1):
            q = m + i * (b - g)
            loc.append(c.rank(q, W, L, H) - c.rank(q - g, W - w, L - a, H - h))
        assert loc[-1] == 0
        if name in ("E2a", "E2d") and h == 235:
            P, U = pop(W - w, L - a, V - 10, H - h)
            B = N - P
            split = [
                (B * (m * A + i * (D + 4 * A - t)) + t * P - D * (J - U) - n * loc[5]) // (m * B)
                for t in (10 * D, D + 4 * A, Q, 11 * D)
            ]
            print("order 5 at 10D, critical point, split, 11D", name, split)
            assert min(split) < 0 < split[2]
        for d in range(u, v + 1):
            P, U = pop(W - w, L - a, V - d, H - h)
            B = N - P
            ends = [max(lo, d * D), hi]
            if b == 4 and ends[0] < D + 3 * A < hi:
                ends.append(D + 3 * A)
            for t in ends:
                eta = A - D
                if b == 4:
                    eta = min(eta, F(t - 4 * D, 3))
                M = (m + i * b) * A - i * (t + eta)
                assert M > 0 and d * D <= t <= hi and B > 0
                val = B * M + t * P - D * (J - U) - n * max(loc)
                vals.append((F(val, m * B), h, d, t, loc.index(max(loc)), val))
    z, *worst = min(vals)
    print(name, "g count", len(loc), "floor", z // 1, "worst", worst, "price", fee, flush=True)
    return z, fee


def boundary():
    """Try to reduce A by 1000 at a fixed E3 shape."""
    w, a, *_, m, W, L, V, H, i, b = rows["E3"]
    h, d, g, t, A0 = 225, 11, 5, 11 * D, A - 1000
    N, J = pop(W, L, V, H)
    P, U = pop(W - w, L - a, V - d, H - h)
    r = m + (b - g) * i
    loc = c.rank(r, W, L, H) - c.rank(r - g, W - w, L - a, H - h)
    val = (N - P) * (m * A0 + i * (4 * A0 + D - t)) + P * t - D * (J - U) - n * loc
    price = c.single(k, A0, h, d, w, a)
    print("E3 at", A0, h, d, g, t, "floor", val // (m * (N - P)), "direct", price, "budget", c.B)
    assert val < 0 and price > c.B


def ledger():
    """Test the early strips, the final cuts and every residual shape."""
    boundary()
    assert ac.P // 2**128 == c.B and A - D > D
    sig = [test(t, r) for t, r in rows.items()]
    finish(A, rows, pr, sig, (3400, 160, 64), 234)


def finish(A, rows, pr, sig, primary, reserve_from):
    """Combine the signed results with the strip, direct and paired cases."""
    assert 1 <= reserve_from <= 234 and ac.P // 2**128 == c.B and A - D > D
    caps = [c.uniform(D, A, *p) for p in pr]
    h, d, w = caps[0]
    assert (h, d, w) == primary
    fixed = (
        ac.exceptional(k, A, (h, d, w + 2))
        + c.mixed(k, A, (1170, 57, 16), caps[2])
        + c.mixed(k, A, (560, 32, 10), caps[3])
    )
    full = fixed + c.mixed(k, A, caps[0], caps[1])
    reserve = fixed + c.mixed(k, A, (h - reserve_from, d - 10, w - 6), caps[1])
    last = [v for _, v in sig] + [c.mixed(k, A, (560, 32, w), u) for w, u in zip([7, 5], caps[4:])]
    directboxes = boxes + [(282, 15)]
    last.extend(c.hc.direct5(k, A, *r) for r in directboxes)
    print("prefix", full, reserve, "late", last, flush=True)

    def small(h, d, w):
        return ac.cost(k, A, h, d, w) if 1 <= d <= h else 0

    pre = {}
    for h in range(561):
        for d in range(33):
            pre[h, d] = max(pre.get((h - 1, d), 0), pre.get((h, d - 1), 0), small(h, d, 3))
    pair = max(
        2 * pre[560, 32],
        max(small(h, d, 4) + pre[560 - h, 32 - d] for d in range(2, 33) for h in range(d, 561)),
    )
    peak = [(max(pair, *last),), (0,)]
    for w in range(3, 8):
        for a in range(1, w // 3 + 1):
            stats = [0, 0]
            for d in range((w + 2) // 3, 33):
                ints = []
                for j, (_, cs) in enumerate(pr[4:], 4):
                    if j == 5 and w != 5:
                        continue
                    for x, y, z, b, *extra in cs:
                        aa, eta = extra + [1, A - D][len(extra) :]
                        if d >= y and w >= z and a >= aa:
                            ints.append(
                                (int(b * D), ac.P if eta == A - D else 4 * D + 3 * eta + 2, x, 560)
                            )
                for z, aa, x, y, u, v, l, r, *_ in rows.values():
                    if (w, a) == (z, aa) and u <= d <= v:
                        ints.append((max(l, d * D), r, x, y))
                ints.sort()
                for h in range(d, 561):
                    q = max(4 * D + 3, d * D)
                    for l, r, x, y in ints:
                        if x <= h <= y and l <= q:
                            q = max(q, r + 1)
                    stats[q <= ac.P] += 1
                    if q > ac.P:
                        continue
                    if w == 5:
                        assert any(h <= i and d <= j for i, j in directboxes), (h, d, q)
                        continue
                    assert w <= 4 or (w, a, d) == (6, 1, 10) and h <= 234, (w, a, h, d, q)
                    j = int(w == 6 and h >= reserve_from)
                    peak[j] = max(peak[j], (c.single(k, A, h, d, w, a), h, d, w, a))
            print("coverage", w, a, stats)
    print("pair", pair, "peak", peak)
    spare = c.B - max(full + peak[0][0], reserve + peak[1][0])
    print("spare", spare)
    assert spare >= 0 and min(sig)[0] > 0
    print("PASS", A, n - A, n - A + 1)


if __name__ == "__main__":
    ledger()
