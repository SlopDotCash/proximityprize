#!/usr/bin/env python3
"""Check the local costs and the full half-rate comparison in mca-colon-ideal.md."""

import argparse
from fractions import Fraction as F
from math import ceil

from probe_mca_residual_quotient import phi
from probe_mca_residual_quotient import rank as C
from probe_mca_residual_quotient import source as S

B = 100000000
J = 250
N = 2**17
LENGTH = 2**30


def uniform(s, h, b, lo, hi, mean, r=2000, ch=0):
    results = []
    for j in [0, J]:
        G = [C(r, h, B) - C(r - o, h - 1, B - j) for o in range(b + 2)]
        inc = G[ch + 1] - G[ch]
        assert inc > 0 and all(g <= G[ch] + inc * (o - ch) for o, g in enumerate(G))
        for w in [lo, hi]:
            gap = (
                S(r * s, h, B)
                - S(r * s - w, h - 1, B - j)
                - G[ch]
                - (mean(w) - ch) * inc
            )
            assert gap > 0, (b, h, j, w, mean(w), gap)
            results.append(gap)
            assert (
                int(2 * r * s) + (b - 1) * h <= 14000 and B + (J - 1) * h <= 101000000
            )
    return min(results)


def linear(s):
    small = []
    for b in range(1, 6):
        for a in range(min(4, b)):
            mode = {
                (1, 0): "D",
                (2, 0): "D",
                (2, 1): "E",
                (3, 1): "E",
                (3, 2): "E",
                (4, 2): "EF",
                (4, 3): "EEEG",
                (5, 3): "G",
            }.get((b, a), "F")
            h = 200 if b == 1 else 500 if b == 5 else 470 if b == 4 and a >= 2 else 300
            for i, M in enumerate(mode):
                lo = F(b, 2) + F(i, 2 * len(mode))
                hi = lo + F(1, 2 * len(mode))

                def charge(miss, z, res, M=M, a=a):
                    if M == "D":
                        return 2 * z(a)
                    if M == "E":
                        return miss + z(a - 1) + z(a)
                    if M == "F":
                        return a * miss + z(0)
                    return (2 * miss + res + 2 * (z(0) + z(a))) * F(1, 9)

                bias = max(
                    o
                    - charge(
                        1 - H,
                        lambda l, o=o, a=a, H=H: max(phi(o, a), H * phi(o, l)),
                        o * o - e * (o + 1) - H * (o - e),
                    )
                    for o in range(b + 2)
                    for e in range(1 + int(o >= 2))
                    for H in [0, 1]
                )

                def mu(w, bias=bias, b=b, charge=charge):
                    return bias + charge(
                        1 - s,
                        lambda l: w - F(l + 1, 2),
                        2 * (b - 1) * w - F(b * b - 1, 2),
                    )

                small.append(uniform(s, h, b, lo, hi, mu, ch=3 if b >= 4 else 0))
    assert len(small) == 18
    print("small", len(small), min(small))
    for h, l, u, fn in [
        (650, "2.5", "2.8", lambda w: F(13, 4) + 3 * (w - F(5, 2))),
        (650, "2.8", "3", lambda w: 4 + (6 * w - 16) / 5),
        (550, "2.5", "3", lambda w: (1 + 16 * w) / 11),
        (1000, "2.5", "3", lambda w: (18 * w - 7) / 11),
        (1000, "2.5", "3", lambda w: (16 + 8 * (w - F(5, 2)) + 2 * w) / 6),
    ]:
        print(
            "quartic",
            h,
            l,
            u,
            uniform(s, h, 5, F(l), F(u), fn, ch=3 if h < 1000 else 0),
        )
    large = []
    for b in range(7, 24):
        l = (68 * b + 50) // 100
        assert all(2 * l * o <= o * o - o + l * (l + 1) for o in range(b + 2))
        large.append(
            uniform(
                s,
                550,
                b,
                F(b, 2),
                F(b + 1, 2),
                lambda w, b=b, l=l: (
                    ((2 * b - 1) * w - F(b * b, 2) + 1 + l * (l + 1)) / (2 * l)
                ),
                r=1000,
            )
        )
    print("large", len(large), min(large))


def higher(s):
    for v in [2, 3, 4]:
        hs = {
            2: [250] * 6 + [350] * 3 + [650] * 6 + [750] * 7,
            3: [250] * 14 + [500] * 7,
            4: [350] * 18 + [650] * 2,
        }[v]
        ts = {
            2: [
                115,
                110,
                105,
                100,
                95,
                90,
                100,
                95,
                90,
                95,
                90,
                80,
                75,
                70,
                70,
                65,
                60,
                60,
                55,
                50,
                50,
                50,
            ],
            3: [70] * 6 + [65] + [55] * 13 + [50],
            4: [70] * 7 + [55] * 7 + [50] * 4 + [45] * 2,
        }[v]
        assert len(ts) == len(hs) == 24 - v
        cases = []
        for b, (h, t) in enumerate(zip(hs, ts), v):
            for quarter in range(2 if (v, b) == (2, 2) else 1):
                lo = F(b, 2)
                hi = lo + F(1, 2)
                if (v, b) == (2, 2):
                    lo, hi, t = (
                        F(4 + quarter, 4),
                        F(5 + quarter, 4),
                        [117, 115][quarter],
                    )
                base = 2000 * s + F(t, 2)
                cuts = {lo, hi}
                for k in (t, t + 1):
                    for z in range(
                        ceil(2 * (base - k * hi)), int(2 * (base - k * lo)) + 1
                    ):
                        cuts.add((base - F(z, 2)) / k)
                assert min(cuts) == lo and max(cuts) == hi
                assert v * int(2 * (base - t * lo)) + (b - v) * h <= min(
                    14000 * v, 24000
                )
                assert v * B + (J - v) * h <= 401000000
                for j in (0, J):
                    G = max(
                        C(q, h, B) - C(q - o, h - v, B - j)
                        for o in range(28)
                        for q in [max(0, 2000 - t * max(o - 1, 0))]
                    )
                    for w in cuts:
                        W = base - t * w
                        gap = S(W, h, B) - S(W - w, h - v, B - j) - G
                        assert gap > 0, (v, b, w, j, gap)
                        cases.append(gap)
        print("v", v, len(cases), min(cases))


def ordinary(s):
    for r, h, b, d in [(17, 4, 2000, 23), (26, 8, 250, 36)]:
        gap = S(r * s, h, b) - C(r, h, b)
        print("primary", r, gap)
        assert gap > 0 and int(2 * r * s) == d
    linear(s)
    higher(s)


def triangle(a):
    return a * (a + 1) // 2


def local():
    for d in range(2, 9):
        for j in range(1, 5):
            # Once 3*j reaches d, the saving is constant.
            quotient = triangle(3 * j) - triangle(max(3 * j - d, 0))
            assert 2 * quotient <= 6 * j * d - 3 * d + 4
        for r in (2, 4, 4000, 611360):
            for length in (1, 7, 100):
                cost = (
                    (length + 3 * d - 1) * triangle(r)
                    - F(3 * d - 4, 2) * r
                    - triangle(d * r)
                    + triangle(d * r - 3 * r // 2)
                )
                assert 8 * cost == (4 * length + 5) * r * r + (4 * length + 6) * r
                assert 8 * triangle(r // 2) <= 5 * r * r + 6 * r


def slack(s, r):
    c = 5 + s
    assert F(".70087712") <= s <= F(".70177") and r >= 4000
    assert c - F(11, 2) * (1 + F(1, r)) > F(19, 100)
    assert 5 * c - c * c / 2 + c / (2 * r) < 15 * (1 + F(1, r))
    return c * c / 4 - F(65, 8) + (c - 33) / (4 * r)


def row_bounds():
    # Normalize by n*r², use the worst reciprocal r and n for each positive term.
    r = 4000
    q = 1 + F(2, r)
    small = F(1, 8) + F(1, 4 * r)
    front = 8 * q + F(1, r)
    assert front * q < F("8.02")
    assert front * (3 * q + F(1, N * r)) < F("24.03")
    assert front * ((8 + F(2, N)) * q + F(1, N * r)) + small < 65
    assert small < F(".126")
    # The lowest possible normalized source, losing the odd-length correction.
    assert (5 + F(".70087712")) ** 2 / 4 - F(25, 4 * N) > F("8.124")
    assert 253 * (F("24.03") - F("1.875")) - 246 * F("8.124") < 3608
    assert 253 * F("8.02") < 2030 and 253 * F("2.001") < 507
    assert 253 * F(".003") + 3608 < 3615
    assert 2030 * F(".003") < 3608 * F(".19") and 507 * F(".003") < 3608 / 2
    assert 253 * (1 + 65 / F(".49")) * F(".003") < 3615


def price(s, r, long_bits, switch, production_bits):
    assert r >= 4000 and r % 2 == 0 and switch >= N
    gap = slack(s, r)
    assert 0 < gap < F(3, 1000)
    scalar = ceil(3615 * r / gap)
    assert gap * (scalar + 1) > 3615 * r
    d = ceil((5 + s) * r) - 1
    assert d >= 14000 and d + scalar >= 101000000
    assert 8 * 23 + 4 * 36 <= 328 and 8 * 2000 + 4 * 250 <= 17000
    assert 7 * 23 <= 161 and 7 * 250 <= 1750
    assert 3 * 5 <= 15 and 3 * 250 <= 750 and (2 * 23 + 1) * 250 == 11750
    fixed = [(328, 17000), (161, 1750), (15, 750)] + [(24000, 401000000)] * 3
    planes = fixed + [(d, d + scalar)]
    assert all(2 * a * (a - 1) < 2**long_bits for a, _ in planes)
    n = LENGTH
    residual = n - ceil(s * n) + 1
    total = sum(a * max(residual, 10 * b) + 5 * b for a, b in planes) + 502 * n + 11750
    assert total < 2**production_bits and 30 + long_bits <= 128 + production_bits

    def gross(items, n):
        return sum(a * n + (10 * a + 5) * b for a, b in items)

    def short(n):
        return gross(fixed[:2], n) + 2 * n + 315000 * n * n

    def middle(n):
        return gross(fixed + [(14000, 101000000)], n) + 502 * n + 11750 + 31000 * n * n

    def long(n):
        return gross(planes, n) + 502 * n + 11750

    assert (
        3 * 250 * 5 * 41 * 100 <= 315000 * 49 and 3 * 250 * 2 * 10 * 100 <= 31000 * 49
    )
    assert all(short(m) < m * 2**long_bits for m in [2, 2**15])
    assert all(middle(m) < m * 2**long_bits for m in [2**15, switch])
    assert long(switch) < switch * 2**long_bits and long(2) - long(1) < 2**long_bits
    print(
        "colon",
        s,
        r,
        "slack",
        gap,
        "d",
        d,
        "scalar",
        scalar,
        "switch",
        switch,
        "linear bits",
        long_bits,
        "production",
        total,
        production_bits,
        "first failure",
        residual,
    )


PROFILES = [
    (".7008825", 668236, 45, 2**29, 74),
    (".700884", 522430, 45, 2**28, 73),
    (".700895", 200926, 42, 2**27, 69),
    (".7009", 157006, 42, 2**26, 68),
    (".701", 29230, 38, 2**23, 61),
    (".7011", 16114, 37, 2**21, 58),
    (".70131", 8298, 35, 2**20, 55),
    (".70146", 6162, 35, 2**19, 54),
    (".7016", 4968, 34, 2**19, 53),
]


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    local()
    row_bounds()
    assert (5 + F(".70087712")) ** 2 < F(65, 2) < (5 + F(".70087713")) ** 2
    ordinary(F(".70087712"))
    for s, *data in PROFILES:
        price(F(s), *data)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
