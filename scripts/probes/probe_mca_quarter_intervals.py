#!/usr/bin/env python3
"""Joint interval caps for mca-quarter-intervals.md. Run with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from functools import cache, partial
from math import ceil

from probe_mca_capped_rank import brion
from probe_mca_fourth_filtration import D, k, mix, n, vol
from probe_mca_sixteenth_interval import B, P, count, popz, rankj
from probe_mca_sixteenth_interval_checks import alt

assert __debug__ and B == P >> 128 and k == 2**28 and n == 2**30


def trans(h, d, w):
    t = (w + 3) // 3
    return [(h + 1, 1, 3, 4), (d + 1, d + 1, 3, d + 1), (t, t, w + 1, max(t, 4))]


A = 485657000
g0, g1, g2 = (2120, 121, 52), (1450, 80, 23), (625, 36, 11)
a = F(31, 5)
uniform = [
    ("Primary", 67, 52, 14, 2120, 28, []),
    ("Bridge", 80, 62, 16, 2300, 34, trans(*g1)),
    ("Early", 150, 117, 33, 4000, 63, trans(*g2)),
    ("Middle", 1500, 1170, 345, 180000, 690, [(2, 2, 6, a), (2, 2, 6, 4, 11 * D // 15)]),
    (
        "Short",
        36000,
        29472,
        7896,
        516000,
        15900,
        [(241, 9, 3, 9), (232, 2, 4, 4), (221, 7, 4, 7), (217, 8, 4, 8), (213, 9, 4, 9)],
    ),
    ("Tall", 12000, 9288, 2722, 29000000, 5400, [(2, 2, 5, 9), (2, 2, 4, 14), (2, 2, 3, 17)]),
]
rows = [
    (5, 2, 7, 2, 625, 4, 9, 70000, 21000, 100000000, 70000, 181100, 4020, 4),
    (5, 8, 8, 8, 625, 8, 9, 70000, 21000, 100000000, 70000, 175000, 3950, 4),
    (4, 9, 10, 182, 190, 9, 11, 85500, 23355, 210000, 46500, 181340, 646, 6),
    (4, 9, 10, 191, 212, 9, 11, 85500, 23355, 210000, 46500, 181340, 600, 6),
    (4, 9, 10, 182, 212, 11, 14, 83500, 23800, 100000000, 83500, 181760, 4500, 6),
    (4, 11, 11, 165, 180, 11, 14, 85500, 25100, 1200000000, 49100, 176500, 4615, 6),
    (4, 11, 11, 181, 212, 11, 14, 85500, 25100, 1400000000, 49100, 176500, 4615, 6),
    (4, 11, 11, 165, 212, 11, 14, 85500, 25100, 100000000, 48500, 176500, 4535, 6),
    (4, 12, 12, 12, 212, 12, 14, 83500, 23800, 100000000, 83500, 172000, 4200, 6),
    (4, 13, 13, 13, 212, 13, 14, 83500, 23800, 100000000, 83500, 168000, 4050, 6),
]
joint = {5: (40200, 1), 6: (40200, 1), 7: (35500, 2)}


# encode in order i,j,l,s,g
@cache
def rg(m, W, L, H, U, K, T, v=None):
    if m <= 0:
        return 0
    bounds = [(0, W), (0, W), (0, L), (0, m - 1), (1, m), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 1), H),
        ((0, 0, 0, 1, 1, 0), m),
        ((0, 1, 2, 0, 0, 0), U),
        ((0, 1, 1, 0, 0, 0), K),
        ((1, 2, 2, 0, 0, 0), T),
    ]
    if v is not None:
        base.append(((1, 1, 1, 1, 0, 0), v))
    # slacks encode as affine functions 1 i j l s g
    u = (0, 0, 0, 0, 1, 0)
    e = (W, -1, -2, -3, 0, 0)
    c = (T, -1, -2, -2, 0, 0)
    f = (L, 0, 0, -1, 0, 0)
    i = (0, 1, 0, 0, 0, 0)
    j = (0, 0, 1, 0, 0, 0)
    a = (U, 0, -1, -2, 0, 0)
    b = (K, 0, -1, -1, 0, 0)
    sub = []

    def add(t, *expr):
        q, *coeff = map(sum, zip(*expr))
        sub.append((tuple(-d for d in coeff[:-1]) + (t, 0), q))

    add(1, e, i, j)
    for p in [u, e, c]:
        add(1, p, p, p)
        add(1, p, p, f)
        if p != u:
            add(4, *([p] * 6 + [i] * 3))
            add(3, p, p, p, p, i, i, f)
            add(1, p, i, f)
        for x, y in [(a, a), (a, f), (j, a), (b, b), (b, f)]:
            add(1, p, x, y)
            if p != u:
                add(2, p, p, i, x, y)
    return brion(bounds, base, sub)


@cache
def pop(W, L, V, H, U, K, T):
    def source(M):
        bounds = [(0, W), (0, W), (0, L), (0, V), (1, M), (0, H)]
        base = [
            ((1, 2, 3, 0, 0, 0), W),
            ((1, 1, 1, 1, 0, 1), H),
            ((2, 2, 2, 2, 1, 0), M),
            ((0, 1, 2, 0, 0, 0), U),
            ((0, 1, 1, 0, 0, 0), K),
            ((1, 2, 2, 0, 0, 0), T),
            ((1, 1, 1, 1, 0, 0), V),
        ]
        return brion(bounds, base, [])

    X = source(2 * V + 1)
    N = source(2 * V + 2) - X
    return N, ((2 * V + 1) * N - X) // 2


def filtered(a, b, A=A):
    z = (28 * b - 23) * a - 14 * b * b + 11
    assert a >= b >= 3 and (k + 4 - ceil(F(k - 1, 3))) * a >= n - A + 1
    return ceil(vol(a, b, 2) * (k + 4) ** 4 - F(z * (k - 1) ** 4, 6))


def prefix(A=A, uniform=uniform):
    mixed = partial(mix, agreements=A)
    u = {name: (H, (m * A - 1) // D, W) for name, m, W, L, H, U, corners in uniform}
    a, b, w = g0
    c = 54
    assert g0 == u["Primary"] and w + 2 == c and w // 3 + 4 <= 24
    assert (
        all(a <= b for a, b in zip(g0, u["Bridge"]))
        and uniform[1][3] >= uniform[0][3]
        and uniform[1][5] >= uniform[0][5]
    )
    t = F(k * n, A)
    B1 = 2 * t + 1
    B2 = 3 * t * t + B1
    p0 = 2 * a * b - b * b
    p1 = 3 * c * (p0 - a * c) + c**3
    e = ceil(24 * a + vol(a, b, c) * (4 * k**3 + 2 * B2) + p1 * B2 + p0 * B1)
    f = ceil(mixed(g0, g0, u["Bridge"]) * (4 * k**3 + 2 * B2))
    s = ceil(4 * k**3 * (mixed(g1, g1, u["Early"]) + mixed(g2, g2, u["Middle"])))
    print("prefix", e, f, s, e + f + s)
    return e + f + s


def coverage(A=A, uniform=uniform, rows=rows, joint=joint, *, degree8=215, cleared=None):
    pre = prefix(A, uniform)
    mixed = partial(mix, agreements=A)
    u = {name: (H, (m * A - 1) // D, W) for name, m, W, L, H, U, corners in uniform}
    fees = [ceil(4 * k**3 * mixed(g2, g2, u[r])) for r in ["Short", "Tall"]]
    for idx, (w, dl, du, hl, hu, lo, hi, W, L, H, U, V, i, b) in enumerate(rows):
        if cleared and idx in cleared:
            fees.append(cleared[idx](rows[idx]))
            continue
        g = (hu, max(du, w + 3), w)
        fees.append(ceil(4 * k**3 * mixed(g, g, (H, V, W))))
    print("aux fees", fees)
    counts = Counter()
    top = {}
    triples = 0
    for w in range(3, 6):
        for d in range((w + 2) // 3, g2[1] + 1):
            for h in range(d, g2[0] + 1):
                triples += 1
                upper = 67 * A - 1
                left = max(4, d) * D
                spans = [
                    (ceil(t * D), upper)
                    for x, y, z, t in uniform[4][-1] + uniform[5][-1]
                    if h >= x and d >= y and w >= z
                ]
                for kap in [1, 2]:
                    z = left
                    signed_spans = [
                        (lo * D, hi * D)
                        for idx, (v, dl, du, hl, hu, lo, hi, *_) in enumerate(rows)
                        if v == w
                        and dl <= d <= du
                        and hl <= h <= hu
                        and (idx not in joint or joint[idx][1] == kap)
                    ]
                    for l, r in sorted(spans + signed_spans):
                        if z >= l:
                            z = max(z, r + 1)
                    if z <= upper:
                        break
                else:
                    continue
                assert w in (3, 4)
                if w == 4 and d >= 8:
                    key = d
                    a = {8: degree8, 9: 181, 10: 181, 11: 163}[d]
                    assert h <= a + 1
                    price = filtered(a, d - 1, A)
                else:
                    key = (w, "plain")
                    price = ceil(
                        vol(max(h - 1, 3, ceil(F(n - A + 1, k))), max(d - 1, 2), w - 2)
                        * (k + 4) ** 4
                    )
                counts[key] += 1
                top[key] = max(top.get(key, (0,)), (price, h, d, w))
    print("coverage", triples, counts, top)
    total = pre + max(fees + [x[0] for x in top.values()])
    print("total, slack", total, B - total, flush=True)
    assert total <= B and triples == 64360
    return total


def signed():
    total_orders = 0
    for j, (w, dl, du, hl, hu, lo, hi, W, L, H, U, V, i, b) in enumerate(rows):
        total_orders += check_row(j, w, dl, du, hl, hu, lo, hi, W, L, H, U, V, i, b)
    assert total_orders == 578


def check_row(j, w, dl, du, hl, hu, lo, hi, W, L, H, U, V, i, b, *, A=A, m=100000, joint=joint):
    assert w in (4, 5) and (w == 4 or U == W)
    G = A - D
    assert H - hu >= max(V, m + i * b + W) and 0 < (m + i * b) * A - i * (hi * D + G) < P
    K, kap = joint.get(j, (None, 0))

    def nj(t, d=0):
        x, y, z, u, v = (
            W - w * bool(t),
            L - bool(t),
            V - (d if t else 0),
            H - t,
            U - 2 * bool(t),
        )
        if K is not None:
            return pop(x, y, z, u, v, K - kap * bool(t), x)
        val = popz(x, y, z, u, v)
        assert val == (alt(u, z, x, y, v), alt(u, z, x, y, v, True))
        return val

    def local(q, x, y, u, v):
        if K is None:
            return rankj(q, x, y, u, v)
        return rg(q, x, y, u, v, K - kap * (x < W), x)

    N, J = nj(0)
    gs = range(b + ceil(F(m, i)) + 1)
    raw = [local(m + i * (b - g), W, L, H, U) for g in gs]

    def costs(h):
        return [raw[g] - local(m + i * (b - g) - g, W - w, L - 1, H - h, U - 2) for g in gs]

    left, right = costs(hl), costs(hu)
    v = []
    assert min(left + right) >= 0 and left[-1] == right[-1] == 0
    for d in range(dl, du + 1):
        for h in (max(hl, d), hu):
            assert hl <= h <= hu and hu > hl
            nums = [x * (hu - h) + y * (h - hl) for x, y in zip(left, right)]
            assert all(x % (hu - hl) == 0 for x in nums)
            r = [x // (hu - hl) for x in nums]
            p, q = nj(h, d)
            dim = N - p
            assert dim > 0
            start = max(d, lo) * D
            end = hi * D
            for x in [start, end] + ([D + 3 * A] if start < D + 3 * A < end else []):
                eta = min(G, F(x - 4 * D, 3))
                val = dim * ((m + i * b) * A - i * (x + eta)) + p * x - D * (J - q) - n * max(r)
                v.append((val // (m * dim), d, h, x, r.index(max(r)), val))
    print("signed", j, "orders", len(gs), "worst", min(v), flush=True)
    assert min(v)[0] > 0
    return len(gs)


def checks(A=A, uniform=uniform):
    G = A - D
    for name, m, W, L, H, U, ts in uniform:
        V = (m * A - 1) // D
        N, J = popz(W, L, V, H, U)
        assert (N, J) == (alt(H, V, W, L, U), alt(H, V, W, L, U, True))
        assert W + m - 1 <= V or name == "Short"
        # Dropping V for this upper bound is safe even for Short.
        R = rankj(m, W, L, H, U)
        S = m * A * N - D * J - n * R
        vals = [S]
        for x, y, z, t, *extra in ts:
            loss = 0
            e = extra[0] if extra else G
            for j in range(1, min(H // x, W // z, L, U // 2) + 1):
                v = min(V - j * y, (m * A - 1 - j * ceil(t * D) - (j - 1) * e) // D)
                if v < 0:
                    break
                box = (H - j * x, v, W - j * z, L - j, U - 2 * j)
                pop = count(*box)
                assert pop == alt(*box)
                loss += e * pop
            vals.append(S - loss)
        print(
            name,
            "caps",
            H,
            V,
            W,
            L,
            U,
            "N,J,R",
            N,
            J,
            R,
            "S",
            S,
            "floors",
            [s // (m * N) for s in vals],
            flush=True,
        )
        assert min(vals) > 0


if __name__ == "__main__":
    assert coverage() == 153514922546947558691356141737379397071
    checks()
    signed()
    print("A, safe, first", A, n - A, n - A + 1)
