#!/usr/bin/env python3
"""Verify the two-height construction at 1/16 in mca-sixteenth-minor.md.

Run python3 -B scripts/probes/probe_mca_sixteenth_minor.py from the checkout.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from probe_mca_signed_minor import ac, c, n, pop

if not __debug__:
    raise RuntimeError("requires assertions")

assert n == 2**30 and ac.P // 2**128 == c.B
k = n // 16
D = k - 1
A = 214209000
Q = 1027 * D // 50
R = 71 * D // 5
# w, h range, d range, delta range (in site degree units), m W L V H i b. Always a=2.
rows = {
    "N": (9, 3, 1350, 3, 11, 8 * D, 12 * D, 40000, 38800, 9120, 130800, 160000000, 1400, 4),
    "I": (8, 3, 1350, 3, 9, 4 * D, 11 * D, 50000, 50000, 11250, 175000, 300000000, 1975, 5),
    "II": (8, 3, 1350, 10, 10, 10 * D, 11 * D, 50000, 50000, 11250, 165000, 300000000, 1925, 5),
    "III": (8, 3, 1350, 3, 12, 11 * D, 13 * D, 50000, 49500, 10750, 158500, 290000000, 1840, 4),
    "IV": (8, 3, 1350, 3, 13, 13 * D, R, 50000, 52300, 10950, 161500, 300000000, 1885, 5),
    "IVb": (8, 3, 1350, 14, 14, 14 * D, R, 50000, 52300, 10950, 159000, 300000000, 1810, 5),
    "V": (8, 3, 1350, 3, 15, R, 16 * D, 50000, 52300, 10950, 159000, 300000000, 1810, 5),
    "VI": (8, 3, 1350, 3, 16, 16 * D, 17 * D, 50000, 55300, 11350, 161500, 300000000, 1840, 6),
    "VII": (8, 3, 1350, 3, 18, 17 * D, 19 * D, 50000, 55300, 11350, 159500, 300000000, 1760, 6),
    "L1": (7, 453, 470, 3, 20, 4 * D, Q, 3000000, 3848100, 878400, 9576000, 9609000, 13440, 7),
    "L2": (7, 470, 500, 3, 20, 4 * D, Q, 1000000, 1282700, 292800, 3192000, 3193000, 4250, 7),
    "L3": (7, 500, 620, 3, 20, 4 * D, Q, 1000000, 1282700, 292800, 3192000, 3193000, 3900, 7),
    "T": (7, 453, 620, 3, 20, Q, 24 * D, 550000, 671000, 122650, 1765500, 14300000000, 20356, 7),
    "U": (
        7,
        360,
        620,
        21,
        23,
        21 * D,
        24 * D,
        400000,
        488000,
        89200,
        1264000,
        9600000000,
        15000,
        7,
    ),
}
g0 = (5580, 242, 88)
g1 = (2200, 85, 22)
g2 = (1350, 42, 10)
profiles = {
    "primary": ((76, 88, 5580, 20), []),
    "early": ((141, 164, 9400, 38), c.trans(2200, 85, 24)),
    "midH": ((5000, 5750, 410000, 1330), c.trans(1350, 42, 12)[:1]),
    "mid": ((5000, 5750, 640000, 1330), c.trans(1350, 42, 12)[1:]),
    "peel": (
        (12000, 13750, 50000000, 3200),
        [
            (3, 3, 10, 4),
            (3, 3, 9, 4, 2, 4 * D // 3),
            (3, 3, 9, 8, 3),
            (3, 3, 9, 12, 2),
            (3, 3, 8, 19, 2),
            (3, 3, 7, 24, 2),
            (3, 3, 9, 13),
            (3, 3, 8, 20),
            (3, 3, 7, 26),
            (2, 2, 6, 28, 2),
        ],
    ),
    "short": (
        (6000, 7300, 190000, 1670),
        [(585, 3, 8, 4), (620, 3, 7, 4), (650, 2, 6, 4), (550, 2, 6, 20, 2)],
    ),
}


def signed(name, row):
    """Check a product quadratic in the last jet, with full contact excess A-D."""
    w, l, r, x, y, lo, hi, m, W, L, V, H, i, b = row
    assert H - r >= max(V, m + b * i + W) and 0 < i and max(H, (m + i * b) * A) < ac.P
    assert (m + i * b) * A > i * (hi + A - D)
    price = c.mixed(k, A, (r, max(y, w + 3), w), (H, V, W))
    N, J = pop(W, L, V, H)
    values = []
    gs = range((m + i - 1) // i + b + 1)
    ranks = [c.rank(m + i * (b - g), W, L, H) for g in gs]
    for h in (l, r):
        costs = [ranks[g] - c.rank(m + i * (b - g) - g, W - w, L - 2, H - h) for g in gs]
        assert costs[-1] == 0
        z = max(costs)
        for d in range(x, y + 1):
            P, U = pop(W - w, L - 2, V - d, H - h)
            B = N - P
            assert B > 0

            def margin(t, B=B, P=P, U=U, z=z):
                return B * (m * A + i * ((b - 1) * A + D - t)) + P * t - D * (J - U) - n * z

            for t in (max(lo, d * D), hi):
                assert d * D <= t <= hi
                values.append(
                    (margin(t), h, d, t, costs.index(z), margin(t) // ((m + (b - 1) * i) * B))
                )
            if h == 453 and d == 20:
                print(
                    name,
                    "slope",
                    P - i * B,
                    "at 20,Q,24",
                    *[margin(t) for t in (20 * D, Q, 24 * D)],
                )
                if name == "L1":
                    assert margin(24 * D) < 0
                if name == "T":
                    assert margin(20 * D) < 0
    print(name, "orders", len(gs), "min", min(values), "price", price, flush=True)
    assert min(values)[0] > 0
    return price


def check():
    """Price the stages, preserving a quadratic survivor in the special case."""
    caps = {key: c.uniform(D, A, *v) for key, v in profiles.items()}
    assert caps["primary"] == g0
    assert 20 * D < Q < 21 * D and 14 * D < R < 15 * D and Q == 1378416046
    assert all(x <= y for x, y in zip(caps["midH"], caps["mid"]))
    fees = {key: signed(key, row) for key, row in rows.items()}

    def price(g, key):
        return c.mixed(k, A, g, caps[key])

    def prefix(res):
        def sub(g):
            return tuple(x - y for x, y in zip(g, res))

        peel = price(sub(g2), "peel")
        if res[2] == 0:
            peel = max(peel, *[fees[key] for key, row in rows.items() if row[0] > 7])
        costs = [
            ac.exceptional(k, A, (g0[0], g0[1], g0[2] + 2)),
            price(sub(g0), "early"),
            price(sub(g1), "mid"),
            peel,
        ]
        print("prefix", res, costs, sum(costs))
        return sum(costs)

    fixed = [prefix((0, 0, 0)), prefix((400, 20, 7))]
    last = [price(g2, "peel"), price(g2, "short")] + [
        fees[key] for key, row in rows.items() if row[0] == 7
    ]
    print("final cuts", last)
    assert A - D > 4 * D // 3 and 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1
    # Include all possible Peel products up to w=9. w=10 covered by first corner.
    direct = {}
    reserved = []
    count = 0
    for w in range(3, 10):
        for a in range(1, w // 3 + 1):
            peak = (0,)
            for d in range((w + 2) // 3, 43):
                intervals = []
                for key in ("peel", "short"):
                    for x, y, z, t, *opts in profiles[key][1]:
                        power, e = opts + [1, A - D][len(opts) :]
                        if w >= z and a >= power and d >= y:
                            intervals.append(
                                (t * D, ac.P if e == A - D else 4 * D + 3 * e + 2, x, 1350)
                            )
                for z, l, r, x, y, u, v, *_ in rows.values():
                    if w == z and a == 2 and x <= d <= y:
                        intervals.append((u, v, l, r))
                intervals.sort()
                for h in range(d, 1351):
                    count += 1
                    start = max(4 * D + 3, d * D)
                    for u, v, l, r in intervals:
                        if l <= h <= r and u <= start:
                            start = max(start, v + 1)
                    if start > ac.P:
                        continue
                    assert w <= 7 or a == 1, (h, d, w, a, start)
                    item = (c.single(k, A, h, d, w, a), h, d, w, a)
                    if h >= 400 and (d, w, a) == (20, 7, 2):
                        reserved.append(item)
                    else:
                        peak = max(peak, item)
            direct[w, a] = peak[0]
            print("direct", w, a, peak)
    # For a reserved final factor, only an index-ten product could have
    # been peeled. It uses the first uniform corner.
    assert g2[2] - 7 == 3 and profiles["peel"][1][0] == (3, 3, 10, 4)
    assert all(peak == 0 for (w, a), peak in direct.items() if w >= 8 and a >= 2)
    pair = 2 * max(direct[3, 1], direct[4, 1])
    peak = max(*last, pair, *direct.values())
    assert len(reserved) == 53 and max(reserved)[1] == 452
    print("examined", count, "pair", pair, "peak", peak, "special", max(reserved))
    for i, v in enumerate([peak, max(reserved)[0]]):
        print("total", fixed[i] + v, "spare", c.B - fixed[i] - v)
        assert c.B >= fixed[i] + v
    print("PASS", A, n - A + 1)


if __name__ == "__main__":
    check()
