#!/usr/bin/env python3
"""Arithmetic for mca-sixteenth-interval.md. Requires assertions."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools
from math import comb

from probe_mca_capped_rank import mixed, single, trans
from probe_mca_interval_minor import popz, rankj
from probe_mca_signed_minor import ac, n
from probe_mca_signed_minor import c as capped
from probe_mca_sixteenth_minor import D, Q, R, g0, g1, g2, k, rows

if not __debug__:
    raise RuntimeError("requires assertions")

A = 213784000
P, B, exceptional = ac.P, capped.B, ac.exceptional
assert n == 2**30 and k == n // 16 and D == k - 1 and P // 2**128 == B


def total(f, lo, hi, d):
    if lo > hi:
        return 0
    n = hi - lo + 1
    v = [f(j) for j in range(lo, lo + min(d + 1, n))]
    if n <= d + 1:
        return sum(v)
    a = 0
    for i in range(d + 1):
        a += comb(n, i + 1) * v[0]
        v = [y - x for x, y in itertools.pairwise(v)]
    return a


def count(H, V, W, L, U):
    V = min(H, V)
    top = min(V, W // 3, L, U // 2)
    if top < 0:
        return 0

    # For each parity of l, all j limits are affine in p = (l-parity)/2.
    # At j<=W-V-2l full i range permitted up to t<=V, else bounded by W.
    # For j in [0,q), subtract sum over i+j+l<= t <= V for i >= W-3l-2j+1.
    # After summing t, cumulate over j via the function F below.
    def part(r):
        stop = (top - r) // 2 + 1
        if stop <= 0:
            return 0
        cuts = {0, stop}
        lines = [
            (0, 0),
            (V - r + 1, -2),
            ((W - 3 * r) // 2 + 1, -3),
            (U - 2 * r + 1, -4),
            (W - V - 2 * r + 1, -4),
        ]
        for a, b in lines:
            for c, d in lines:
                if b > d:
                    t = (c - a) // (b - d) + 1
                    if 0 < t < stop:
                        cuts.add(t)

        # f(q)=sum_{t=q}^V (t-q+1)*(H+1-t)
        # sum_{q>=s}f(q)=(H+1-V)*binom(V-s+3,3)+binom(V-s+3,4)
        def F(s):
            x = V - s + 3
            return 0 if x < 3 else x * (x - 1) * (x - 2) * (4 * (H + 1 - V) + x - 3) // 24

        def layer(p):
            l = 2 * p + r
            q = min(V - l, (W - 3 * l) // 2, U - 2 * l) + 1
            a = max(0, W - V - 2 * l + 1)
            val = F(l) - F(l + q)
            if q > a:
                val -= F(W + 2 - 2 * l - q) - F(W + 2 - 2 * l - a)
            return val

        cuts = sorted(cuts)
        return sum(total(layer, a, b - 1, 4) for a, b in itertools.pairwise(cuts))

    return part(0) + part(1)


profiles = {
    "primary": ((76, 88, 5580, 20), []),
    "early": ((141, 164, 9400, 38), trans(2200, 85, 24)),
    "midH": ((5000, 5750, 410000, 1330), trans(1350, 42, 12)[:1]),
    "mid": ((5000, 5800, 1000000, 1460), trans(1350, 42, 12)[1:]),
    "peel": (
        (12000, 13800, 50000000, 3381),
        [
            (4, 4, 10, 4, 2),
            (4, 4, 10, 8),
            (4, 4, 10, 4, 1, 4 * D // 3),
            (3, 3, 9, 4, 2, 4 * D // 3),
            (3, 3, 9, 8, 3),
            (3, 3, 8, 19, 2),
            (3, 3, 7, 24, 2),
            (3, 3, 9, 15),
            (3, 3, 8, 22),
            (3, 3, 7, 27),
            (2, 2, 6, 28, 2),
        ],
    ),
    "peel9": ((12000, 13800, 50000000, 3381), [(3, 3, 9, 12, 2)]),
    "short": (
        (6000, 7300, 190000, 1670),
        [(585, 3, 8, 4), (540, 3, 8, 21), (620, 3, 7, 4), (650, 2, 6, 4), (550, 2, 6, 20, 2)],
    ),
}


def params(name, z):
    w, l, r, x, y, lo, hi, m, W, L, V, H, i, b = rows[name]
    U = W * (45 if name in ("T", "U") else 47) // 100
    if w == 8:
        if z == 4 and name in ("IV", "VI"):
            U = 46 * W // 100
        if z == 4:
            if name == "I":
                V, i = 172500, 1965
            elif name not in ("VI", "VII"):
                i -= 15
        else:
            i = 1850 if name == "I" else i - 40
    return w, l, r, x, y, lo, hi, m, W, L, V, H, i, b, U


def signed(name, z):
    w, l, r, x, y, lo, hi, m, W, L, V, H, i, b, U = params(name, z)
    assert z in ([4, 5] if w == 8 else [4] if w == 7 else [None])
    assert H - r >= max(V, m + b * i + W) and i > 0 and max(H, (m + i * b) * A) < P
    assert (m + i * b) * A > i * (hi + A - D)
    price = mixed(k, A, (r, max(y, w + 3), w), (H, V, W))
    if z is None:
        U = W
        z = 0
    N, J = popz(W, L, V, H, U)
    gs = range((m + i - 1) // i + b + 1)
    ranks = [rankj(m + i * (b - g), W, L, H, U) for g in gs]
    values = []
    for h in (l, r):
        costs = [ranks[g] - rankj(m + i * (b - g) - g, W - w, L - 2, H - h, U - z) for g in gs]
        assert costs[-1] == 0
        peak = max(costs)
        for d in range(x, y + 1):
            Np, Jp = popz(W - w, L - 2, V - d, H - h, U - z)
            size = N - Np
            assert size > 0
            for t in (max(lo, d * D), hi):
                assert d * D <= t <= hi
                F = size * (m * A + i * ((b - 1) * A + D - t)) + Np * t - D * (J - Jp) - n * peak
                values.append((F // ((m + (b - 1) * i) * size), h, d, t, costs.index(peak), F))
    print("signed", name, z, U, i, V, len(gs), min(values), "price", price, flush=True)
    assert min(values)[0] > 0
    return price


def check_signed():
    return {
        name: max(
            signed(name, z) for z in ([4, 5] if row[0] == 8 else [4] if row[0] == 7 else [None])
        )
        for name, row in rows.items()
    }


def uniform(name):
    (m, W, H, L), corners = profiles[name]
    U = W * (49 if name in ("mid", "peel") else 47) // 100
    V = (m * A - 1) // D
    assert H >= V >= m + W and max(H, m * A) < P
    N, J = popz(W, L, V, H, U)
    assert N == count(H, V, W, L, U)
    surplus = m * A * N - D * J - n * rankj(m, W, L, H, U)
    margins = [surplus]
    for x, y, w, t, *opt in corners:
        a, eta = opt + [1, A - D][len(opt) :]
        assert 0 < eta <= A - D and t >= max(y, 4)
        loss = 0
        # z >= 2a by the monomial attaining the third exponent.
        for j in range(1, 1 + min(H // x, V // y, W // w, L // a, U // (2 * a))):
            v = min(V - j * y, (m * A - 1 - j * t * D - (j - 1) * eta) // D)
            if v < 0:
                break
            loss += eta * count(H - j * x, v, W - j * w, L - j * a, U - 2 * a * j)
        assert loss > 0
        margins.append(surplus - loss)
    print(
        "uniform",
        name,
        (m, W, H, L, V, U),
        surplus,
        min(margins),
        [t // (m * N) for t in margins],
        flush=True,
    )
    assert min(margins) > 0
    return H, V, W


def finish(fees):
    """Price the stages, preserving a quadratic survivor in the special case."""
    caps = {key: uniform(key) for key in profiles}
    assert caps["peel9"] == caps["peel"]
    assert caps["primary"] == g0
    assert 20 * D < Q < 21 * D and 14 * D < R < 15 * D and Q == 1378416046
    assert all(x <= y for x, y in zip(caps["midH"], caps["mid"]))

    def price(g, key):
        return mixed(k, A, g, caps[key])

    def prefix(res):
        def sub(g):
            return tuple(x - y for x, y in zip(g, res))

        peel = price(sub(g2), "peel")
        if res[2] == 0:
            peel = max(peel, *[fees[key] for key, row in rows.items() if row[0] > 7])
        costs = [
            exceptional(k, A, (g0[0], g0[1], g0[2] + 2)),
            price(sub(g0), "early"),
            price(sub(g1), "mid"),
            peel,
        ]
        print("prefix", res, costs, sum(costs))
        return sum(costs)

    fixed = [prefix((0, 0, 0)), prefix((430, 20, 7))]
    last = [price(g2, "peel"), price(g2, "short")] + [
        fees[key] for key, row in rows.items() if row[0] == 7
    ]
    print("final cuts", last)
    assert A - D > 4 * D // 3 and 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1
    # Include all possible Peel products through w=10. Short is only a singleton cut.
    direct = {}
    reserved = []
    count = 0
    for w in range(3, 11):
        for a in range(1, w // 3 + 1):
            peak = (0,)
            for d in range((w + 2) // 3, 43):
                intervals = []
                for key in ("peel", "peel9", "short"):
                    if key == "short" and (w == 10 or (w >= 8 and a >= 2)):
                        continue
                    for x, y, z, t, *opts in profiles[key][1]:
                        power, e = opts + [1, A - D][len(opts) :]
                        if w >= z and a >= power and d >= y:
                            intervals.append(
                                (t * D, P if e == A - D else 4 * D + 3 * e + 2, x, 1350)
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
                    if start > P:
                        continue
                    assert w <= 7 or (w <= 9 and a == 1), (h, d, w, a, start)
                    item = (single(k, A, h, d, w, a), h, d, w, a)
                    if h >= 430 and (d, w, a) == (20, 7, 2):
                        reserved.append(item)
                    else:
                        peak = max(peak, item)
            direct[w, a] = peak[0]
            print("direct", w, a, peak)
    # For a reserved final factor, only an index-ten product could have
    # been peeled. It uses the first uniform corner as the survivor has a=2.
    assert g2[2] - 7 == 3 and profiles["peel"][1][0] == (4, 4, 10, 4, 2)
    assert all(peak == 0 for (w, a), peak in direct.items() if w >= 8 and a >= 2)
    pair = 2 * max(direct[3, 1], direct[4, 1])
    peak = max(*last, pair, *direct.values())
    assert len(reserved) == 23 and max(reserved)[1] == 452
    print("examined", count, "pair", pair, "peak", peak, "special", max(reserved))
    for i, v in enumerate([peak, max(reserved)[0]]):
        print("total", fixed[i] + v, "spare", B - fixed[i] - v)
        assert B >= fixed[i] + v
    print("PASS", A, n - A + 1)


if __name__ == "__main__":
    finish(check_signed())
