#!/usr/bin/env python3
"""Independent slopes for the quarter-rate bound in mca-quarter-slopes.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from functools import partial
from math import ceil

from probe_mca_fourth_filtration import NJ, D, R, ac, budget, jet, k, n, vol
from probe_mca_fourth_filtration import mix as mixed

if not __debug__:
    raise RuntimeError("requires assertions")
A = 485800000
mix = partial(mixed, agreements=A)
base = ac.tables(20000)[1]


def pop(H, V, W, L):
    return base(H, V, W) - base(H - L - 1, V - L - 1, W - 3 * L - 3)


def price(a, b):
    z = (28 * b - 23) * a - 14 * b * b + 11
    val = ceil(vol(a, b, 2) * (k + 4) ** 4 - F(z * (k - 1) ** 4, 6))
    assert jet(a, b) == val
    return val


G = A - D
g0, g1, g2 = (1990, 121, 52), (1342, 75, 22), (603, 35, 11)
short = [
    (228, 9, 3, 9),
    (149, 21, 3, 21),
    (227, 4, 4, 4),
    (216, 7, 4, 7),
    (212, 8, 4, 8),
    (208, 9, 4, 9),
    (204, 10, 4, 10),
]
tall = [(2, 2, 5, F(17, 2)), (10, 10, 4, 13)]


def trans(g):
    h, d, w = g
    t = ceil(F(w + 1, 3))
    return [(h + 1, 1, 3, 4), (d + 1, d + 1, 3, d + 1), (t, t, w + 1, t)]


uniform = [
    ("primary", 67, 52, 14, 1990, []),
    ("bridge", 80, 62, 16, 2200, trans(g1)),
    ("early", 150, 117, 33, 4000, trans(g2)),
    ("middle", 1500, 1170, 345, 205000, [(2, 2, 6, 4)]),
    ("short", 24000, 19648, 5264, 344000, short),
    ("tall", 6000, 4644, 1361, 16000000, tall),
]
u = {}


def rununiform():
    for name, m, w, l, h, strips in uniform:
        v = (m * A - 1) // D
        u[name] = (h, v, w)
        N, J = NJ(w, l, v, h)
        assert N == pop(h, v, w, l)
        r = R(m, w, l, h, v)
        surplus = m * A * N - D * J - n * r
        margins = [surplus]
        for x, y, z, t in strips:
            debit = 0
            for j in range(1, min(w // z, l) + 1):
                b = min(v - j * y, (m * A - 1 - j * ceil(t * D) - (j - 1) * G) // D)
                debit += G * pop(h - j * x, b, w - j * z, l - j)
            margins.append(surplus - debit)
        print(name, v, N, J, r, margins)
        assert min(margins) > 0
    assert u["primary"] == g0 and all(x <= y for x, y in zip(g0, u["bridge"]))
    assert uniform[0][3] <= uniform[1][3]


def prefix():
    a, b, _ = g0
    c = 54
    theta = F(k * n, A)
    B1 = 2 * theta + 1
    B2 = 3 * theta**2 + B1
    p0 = 2 * a * b - b * b
    p1 = 3 * c * (p0 - a * c) + c**3
    e = ceil(24 * a + vol(a, b, c) * (4 * k**3 + 2 * B2) + p1 * B2 + p0 * B1)
    f = mix(g0, g0, u["bridge"])
    E = mix(g1, g1, u["early"])
    M = mix(g2, g2, u["middle"])
    parts = [e, ceil(f * (4 * k**3 + 2 * B2)), ceil(4 * k**3 * (E + M))]
    print("prefix", parts, sum(parts))
    return sum(parts)


# w,dlo,dhi,hmin,hmax,delta lower and upper in D,H,W,L,V,i,b
signed = [
    (4, 10, 10, 182, 190, 10, 11, 210000, 85500, 23355, 181340, 646, 6),
    (4, 10, 10, 191, 203, 10, 11, 210000, 85500, 23355, 181340, 610, 6),
    (4, 10, 10, 10, 203, 11, 13, 100000000, 83500, 23800, 181760, 4500, 6),
    (4, 11, 11, 11, 203, 11, 13, 100000000, 83500, 23800, 177000, 4525, 6),
    (4, 12, 12, 12, 203, 12, 13, 100000000, 83500, 23800, 172000, 4200, 6),
    (5, 2, 6, 2, 603, 4, F(17, 2), 100000000, 75000, 22000, 181100, 4302, 4),
    (5, 7, 7, 7, 603, 7, F(17, 2), 100000000, 75000, 22000, 181100, 4250, 4),
    (5, 8, 8, 8, 603, 8, F(17, 2), 100000000, 73000, 21500, 175000, 4100, 4),
]


def signs():
    out = []
    for idx, (w, dl, du, hl, hu, x, y, H, W, L, V, i, b) in enumerate(signed):
        m = 100000
        assert H < ac.P and (m + i * b) * A < ac.P
        assert H - hu >= max(V, m + i * b + W)
        N, J = NJ(W, L, V, H)
        margins = []
        for d in range(dl, du + 1):
            lo, hi = max(x, d) * D, (y * D) // 1
            for h in [max(hl, d), hu]:
                P, Q = NJ(W - w, L - 1, V - d, H - h)
                B = N - P
                assert B > 0
                r = []
                for g in range(b + ceil(F(m, i)) + 1):
                    q = max(m + i * (b - g), 0)
                    r.append(R(q, W, L, H) - R(q - g, W - w, L - 1, H - h))
                assert r[-1] == 0 and min(r) >= 0
                xs = [lo, hi]
                if w == 5 and lo < D + 3 * A < hi:
                    xs += [D + 3 * A]
                entry = []
                for z in xs:
                    eta = G if w == 4 else min(G, F(z - 4 * D, 3))
                    M = (m + i * b) * A - i * (z + eta)
                    assert M > 0
                    entry.append((B * M + P * z - D * (J - Q) - n * max(r)) // (m * B))
                margins += entry
                print("signed", idx, d, h, len(r), r.index(max(r)), entry)
        body = (hu, max(du, w + 3), w)
        out.append(ceil(4 * k**3 * mix(body, body, (H, V, W))))
        print("row", idx, min(margins), out[-1])
        assert min(margins) > 0
    return out


def control():
    """Using just the outer degrees misses a negative margin at the bend."""
    m, i, b, d, h = 100000, 4250, 4, 6, 6
    W, L, V, H = 75000, 22000, 181100, 100000000
    N, J = NJ(W, L, V, H)
    P, Q = NJ(W - 5, L - 1, V - d, H - h)
    B = N - P
    loss = max(
        R(q, W, L, H) - R(q - g, W - 5, L - 1, H - h)
        for g in range(b + ceil(F(m, i)) + 1)
        for q in (max(m + i * (b - g), 0),)
    )

    def floor(z):
        M = (m + b * i) * A - i * (z + min(G, F(z - 4 * D, 3)))
        return (B * M + P * z - D * (J - Q) - n * loss) // (m * B)

    assert floor(6 * D) > 0 and floor(8 * D) > 0 and floor(D + 3 * A) == -80692


def main():
    control()
    rununiform()
    pre = prefix()
    other = [ceil(4 * k**3 * mix(g2, g2, u[name])) for name in ("short", "tall")]
    print("short,tall", other)
    other += signs()
    costs = {}
    stats = Counter()
    num = 0
    for w in range(3, 6):
        for d in range((w + 2) // 3, g2[1] + 1):
            for h in range(d, g2[0] + 1):
                num += 1
                low = max(4, d) * D
                high = 67 * A - 1
                spans = [
                    (ceil(t * D), high)
                    for x, y, z, t in short + tall
                    if h >= x and d >= y and w >= z
                ]
                spans += [
                    (max(d, x) * D, (y * D) // 1)
                    for j, dl, du, hl, hu, x, y, *_ in signed
                    if w == j and dl <= d <= du and hl <= h <= hu
                ]
                for lo, hi in sorted(spans):
                    if lo <= low:
                        low = max(low, hi + 1)
                if low > high:
                    continue
                assert w <= 4
                if w == 4 and d >= 8:
                    a = {8: 210, 9: 206, 10: 180}[d]
                    b = d - 1
                    assert h <= a + 1 and (k + 4 - ceil(F(k - 1, 3))) * a >= n - A + 1
                    if (a, b) not in costs:
                        costs[a, b] = price(a, b)

                    kind = d
                    val = costs[a, b]
                else:
                    a = max(h - 1, 3, ceil(F(n - A + 1, k)))
                    b = max(d - 1, 2)
                    kind = "plain"
                    val = ceil(vol(a, b, w - 2) * (k + 4) ** 4)
                stats[kind] += 1
                costs[kind] = max(costs.get(kind, (-1,)), (val, h, d, w))
    print("traversal", num, stats)
    print("direct maxima", [costs[q] for q in stats])
    total = pre + max(other + [costs[q][0] for q in stats])
    print("total, slack", total, budget - total)
    assert total <= budget
    print("A, first failure lower bound", A, n - A + 1)


if __name__ == "__main__":
    main()
