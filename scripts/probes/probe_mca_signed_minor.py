#!/usr/bin/env python3
"""Exact arithmetic for mca-signed-minor.md at rates 1/8 and 1/16.

Run python3 -B scripts/probes/probe_mca_signed_minor.py. Uses the existing
capped local rank, strip, Hilbert and direct-count routines. No input files.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache

import probe_mca_capped_rank as c

ac, n = c.ac, c.n
if not __debug__:
    raise RuntimeError("requires assertions")
A8, A16 = 322310399, 214331200
# w,a,hlo,hhi,dlo,dhi,lo,hi,m,W,L,V,H,i,b. Degree interval [max(d,lo),hi] * D.
signed8 = [
    (6, 1, 2, 560, 2, 9, 9, 13, 400000, 354358, 97882, 990000, 90000000000, 17200, 5),
    (6, 1, 234, 560, 10, 10, 10, 11, 400000, 354356, 97880, 972580, 96000000000, F(168827, 10), 5),
    (6, 1, 2, 560, 2, 12, 11, 13, 400000, 354358, 97882, 960600, 40000000000, 16000, 5),
    (5, 1, 2, 305, 15, 15, 15, 16, 400000, 425000, 110000, 972600, 40000000000, 18800, 7),
    (5, 1, 2, 305, 15, 17, 16, 18, 400000, 425000, 110000, 972600, 40000000000, 18000, 7),
    (6, 1, 2, 560, 2, 9, 4, 9, 400000, 332333, 91000, 960600, 40000000000, 16401, 4),
]
signed16 = [
    (8, 2, 3, 1350, 3, 9, 4, 12, 50000, 50000, 11250, 175000, 300000000, 1975, 5),
    (8, 2, 3, 1350, 10, 12, 4, 12, 50000, 50000, 11250, 165000, 300000000, 1925, 5),
    (8, 2, 3, 1350, 3, 14, 12, 15, 50000, 51800, 11200, 164000, 300000000, 1850, 5),
    (8, 2, 3, 1350, 3, 16, 15, 17, 50000, 51800, 11200, 160000, 300000000, 1800, 5),
    (7, 2, 400, 494, 3, 19, 19, 20, 50000, 61000, 11000, 162000, 1650000000, 1985, 7),
    (7, 2, 400, 590, 3, 21, 20, 22, 50000, 61000, 11000, 160000, 1000000000, 1975, 7),
]


@cache
def pop(W, L, V, H):
    assert H >= V >= W >= 3 * L >= 0
    # S(2V+1) = (2V+1)N-2J. Both strict cutoffs stay in the same layer.
    x = c.source(2, W, L, 2 * V + 1, H)
    N = c.source(2, W, L, 2 * V + 2, H) - x
    J, r = divmod((2 * V + 1) * N - x, 2)
    assert r == 0
    return N, J


def signed(rate, A, row):
    """Check the extrema on every fixed jet degree, using both height endpoints."""
    k = n // rate
    D = k - 1
    mu = n if row == signed8[1] else 1
    e = mu - 1
    w, a, h0, h1, d0, d1, lo, hi, m, W, L, V, H, i, b = row
    price = c.mixed(k, A, (h1, max(d1, w + 3), w), (H, V, W), a == 1)
    m, W, L, V, H, i = (int(x * mu) for x in (m, W, L, V, H, i))
    assert i >= e and H - h1 >= max(V, m + b * i + W) and max(H, m * A + b * i * A) < ac.P
    N, J = pop(W, L, V, H)
    vals = []
    for h in [h0, h1]:

        def diff(g, h=h):
            r = m + i * (b - g)
            return c.rank(r, W, L, H) - c.rank(r - g, W - w, L - a, H - h)

        loc = [diff(g) for g in range((m + i - 1) // i + b + 1)]
        assert loc[-1] == 0
        for d in range(d0, d1 + 1):
            P, U = pop(W - w, L - a, V - d, H - h)

            def size(t, d=d, h=h):
                return pop(W + t * w, L + t * a, V + t * d, H + t * h)[0]

            enlarged = size(e) - size(e - 1)
            B = N - P
            ends = [max(d, lo) * D, hi * D]
            if b == 4 and ends[0] <= D + 3 * A <= ends[1]:
                ends.append(D + 3 * A)
            for delta in ends:
                M = m * A + i * ((b - 1) * A + D - delta)
                if b == 4:
                    assert i % 3 == 0 and mu == 1 and rate == 8 and a == 1
                    M = max(M, (m + b * i) * A - (i // 3) * 4 * (delta - D))
                assert M > e * (A - D) and hi * D >= delta
                Q = B * M + P * delta - D * (J - U) - n * max(loc)
                z = 4 * Q - 3 * e * enlarged * (A - D)
                vals.append(
                    (z, h, d, delta, loc.index(max(loc)), z // (4 * m * B), Q - e * B * (A - D))
                )
    print(
        "signed",
        rate,
        row,
        "i",
        i,
        "price",
        price,
        "corners",
        len(vals),
        "worst",
        min(vals),
        flush=True,
    )
    assert min(vals)[0] > 0
    if row == signed8[1]:
        assert min(vals)[-1] < 0
    return price


boxes = [(305, 14), (325, 13), (358, 12), (393, 11), (450, 10), (500, 9), (560, 8)]


def profiles(rate):
    D = n // rate - 1
    if rate == 8:
        return [
            ((67, 64, 3250, 16), []),
            ((121, 118, 5000, 30), c.trans(1170, 57, 18)),
            ((1200, 1200, 45000, 300), c.trans(560, 32, 12)),
            ((2200, 2112, 220000, 528), [(3, 3, 8, 4)]),
            (
                (12000, 11280, 20000000, 2820),
                [(3, 3, 7, 7), (3, 3, 7, 4, 1, D), (2, 2, 6, 13), (2, 2, 5, 18)],
            ),
            ((24000, 21960, 200000000, 3800), [(2, 2, 6, 8, 2), (2, 2, 6, 4, 2, 4 * D // 3)]),
            ((6000, 6060, 112000, 1515), [(h + 1, d, 5, d) for h, d in boxes[:-1]]),
        ]
    end = c.trans(1350, 42, 12)
    return [
        ((72, 82, 6400, 19), []),
        ((141, 164, 9000, 38), c.trans(2200, 85, 24)),
        ((5000, 5750, 432000, 1330), end[:2]),
        ((5000, 5750, 510000, 1330), end[2:]),
        (
            (12000, 13680, 60000000, 3200),
            [
                (3, 3, 10, 4),
                (3, 3, 9, 4, 2, 4 * D // 3),
                (3, 3, 9, 8, 2),
                (3, 3, 8, 17, 2),
                (3, 3, 7, 22, 2),
                (3, 3, 9, 11),
                (3, 3, 8, 19),
                (3, 3, 7, 25),
                (2, 2, 6, 28, 2),
            ],
        ),
        (
            (6000, 7140, 204000, 1640),
            [
                (600, 3, 9, 4),
                (560, 3, 8, 4),
                (590, 3, 7, 4),
                (650, 2, 6, 4),
                (520, 2, 6, 20, 2),
                (495, 2, 7, 18, 2),
                (515, 2, 7, 17, 2),
                (560, 2, 7, 16, 2),
            ],
        ),
    ]


def verify(rate, A):
    """Price the stages, then cover the integer weighted degrees at each remaining shape."""
    k = n // rate
    D = k - 1
    assert 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1 and A - D > 4 * D // 3
    sg = signed8 if rate == 8 else signed16
    sgfees = [signed(rate, A, row) for row in sg]
    pr = profiles(rate)
    caps = [c.uniform(D, A, *p) for p in pr]
    h, d, w = caps[0]
    prefix = [ac.exceptional(k, A, (h, d, w + 2)), c.mixed(k, A, caps[0], caps[1])]

    def cut(g, u):
        return c.mixed(k, A, g, u)

    if rate == 8:
        prefix.extend([cut((1170, 57, 16), caps[2]), cut((560, 32, 10), caps[3])])
        last = sgfees.copy()
        last.extend(cut(g, t) for g, t in zip([(560, 32, 7), (560, 12, 6), (560, 32, 5)], caps[4:]))
        last.extend(c.hc.direct5(k, A, *box) for box in boxes)
        X, Y, Z = 560, 32, 7
    else:
        assert caps[3][0] > caps[2][0] and caps[3][1:] == caps[2][1:]
        prefix.append(cut((2200, 85, 22), caps[3]))
        peel = [cut((1350, 42, 10), caps[4])] + sgfees[:4]
        print("peel choices", peel)
        prefix.append(max(peel))
        last = sgfees[4:] + [cut((1350, 42, 10), t) for t in caps[4:]]
        X, Y, Z = 1350, 42, 9
    print("prefix", prefix, "alternatives", last)
    # Direct pricing on every remaining (h,d,w,a). The pair case is separated.
    totals = {}
    for w in range(3, Z + 1):
        for a in range(1, w // 3 + 1):
            top = (0,)
            for d in range((w + 2) // 3, Y + 1):
                intervals = []
                for idx, (_, corners) in enumerate(pr[4:], 4):
                    if rate == 8 and idx == 5 and (w != 6 or d > 12):
                        continue
                    if rate == 8 and idx == 6 and w != 5:
                        continue
                    for x, y, z, b, *args in corners:
                        power, eta = args + [1, A - D][len(args) :]
                        if d >= y and w >= z and a >= power:
                            intervals.append(
                                (b * D, ac.P if eta == A - D else 4 * D + 3 * eta + 2, x, X)
                            )
                for z, aa, x, y, t, j, l, r, *_ in sg:
                    if w == z and a == aa and t <= d <= j:
                        intervals.append((max(l, d) * D, r * D, x, y))
                intervals.sort()
                for h in range(d, X + 1):
                    start = max(4 * D + 3, d * D)
                    for l, r, x, y in intervals:
                        if x <= h <= y and l <= start:
                            start = max(start, r + 1)
                    if start > ac.P:
                        continue
                    if rate == 8 and w == 5:
                        assert any(h <= x and d <= y for x, y in boxes)
                        continue
                    if rate == 8 and w >= 6:
                        assert (w, a, d) == (6, 1, 10) and h < 234
                    if rate == 16 and w >= 8:
                        assert a == 1
                    top = max(top, (c.single(k, A, h, d, w, a), h, d, w, a))
            print("direct", w, a, top)
            totals[w, a] = top[0]
    if rate == 16:
        pair = 2 * max(totals[3, 1], totals[4, 1])
    else:

        def small(h, d, w):
            return ac.cost(k, A, h, d, w) if 1 <= d <= h else 0

        pre = {}
        for h in range(X + 1):
            for d in range(Y + 1):
                pre[h, d] = max(pre.get((h - 1, d), 0), pre.get((h, d - 1), 0), small(h, d, 3))
        pair = max(
            2 * pre[X, Y],
            max(
                small(h, d, 4) + pre[X - h, Y - d] for d in range(2, Y + 1) for h in range(d, X + 1)
            ),
        )
    peak = max(pair, max(last), max(totals.values()))
    spare = c.B - sum(prefix) - peak
    print("pair", pair, "fixed", sum(prefix), "peak", peak, "spare", spare)
    assert spare >= 0
    expected = {
        8: (11115186475810180099148237011208074122, 142358951500302571496283918563950375318),
        16: (12965555206375319074882185641870391327, 140978247247172600520305880598975571138),
    }
    assert (sum(prefix), peak) == expected[rate]
    print("PASS", rate, A, n - A + 1)


if __name__ == "__main__":
    verify(8, A8)
    verify(16, A16)
