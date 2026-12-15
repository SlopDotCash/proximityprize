"""A joint support for the third derivative and the original jets.

Compute normalized mixed volumes by polarization over the integers.
Check the local interpolation surpluses with the original contact ranks.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from probe_mca_prolonged_jets import surplus
from probe_sponsor_mca_shortened_jets import N, BUDGET, BLS, degree

PROFILES = (
    (
        2,
        732837766,
        (
            (221, 99, 47, 299, 890464),
            (221, 96, 46, 301, 13580240),
            (229, 101, 44, 312, 177089),
            (434, 197, 94, 591, 18678),
        ),
    ),
    (
        4,
        489145075,
        (
            (254, 161, 79, 461, 1924822),
            (254, 160, 78, 462, 2362659),
            (262, 164, 76, 477, 443624),
            (508, 325, 159, 925, 34880),
        ),
    ),
    (
        8,
        327019032,
        (
            (310, 241, 107, 753, 2866625),
            (310, 239, 107, 755, 3156829),
            (314, 243, 105, 765, 1692086),
            (620, 485, 215, 1510, 74237),
        ),
    ),
    (
        16,
        219655421,
        (
            (380, 359, 146, 1240, 2918899),
            (384, 358, 146, 1256, 2476908),
            (388, 364, 144, 1269, 2150596),
            (744, 703, 287, 2435, 154188),
        ),
    ),
)


def volume4(h, v, q, a):
    return 12 * a * (q - a) * (h * (2 * v - q) - v * v) + q**4 - (q - a) ** 4 - a**4


def volume5(h, v, q, a, b):
    # Closed five-point Newton-Cotes is exact for the quartic slices.
    s = 0
    for i, c in enumerate([7, 32, 12, 32, 7]):
        z = i * b
        s += c * volume4(4 * h - z, 4 * v - z, 4 * q - 3 * z, 4 * a - 2 * z)
    x, r = divmod(b * s, 18 * 256)
    assert not r
    return x


def graph(h, v, w, l):
    p = (h - 1, v - 1, w - 1, l, 1)
    g = (h, v, w, l, 0)
    d = (h, v, w + 1, l + 1, 1)
    # Sum over all subsets of the five bodies, grouping equal Taylor copies.
    m = 0
    for i, c in enumerate([-1, 3, -3, 1]):
        for j in range(2):
            for a in range(2):
                m += (
                    (-1) ** (j + a)
                    * c
                    * volume5(*(i * x + j * y + a * z for x, y, z in zip(p, g, d)))
                )
    assert m % 120 == 0
    return m // 120


def cost(den, A, rows):
    k = N // den
    _, w, l, v, h = map(min, zip(*rows))
    _, W, _, V, H = map(max, zip(*rows))
    theta = Q(k * N, A)
    assert v == rows[0][3] and h > v > w + 1 and w - 1 > 2 * l and l > 2
    assert k >= 4 and theta >= v and (h - 1) * k >= N - A + 1
    assert all(m * A < BLS for m, *_ in rows)
    regular = graph(h, v, w, l) * k**3
    extra = 4 * h + (v + 4) * degree(w, v, h) * (2 * theta) ** 2
    residual = rows[0][4] + (v + 1) * degree(W, V, H) * (2 * theta) ** 2
    return regular + extra + residual


def check_small():
    # Sum the fourth-power slice integral using independent rational
    # integration of a product of four linear factors.
    from itertools import product

    def integral(factors, end):
        return sum(
            Q(end ** (sum(mask) + 1), sum(mask) + 1)
            * prod(pair[bit] for pair, bit in zip(factors, mask, strict=True))
            for mask in product((0, 1), repeat=4)
        )

    from math import prod

    for h, v, w, a, b in [(40, 28, 15, 6, 2), (30, 20, 13, 5, 0), (22, 15, 12, 5, 1)]:
        u = (h, -1)
        t = (v, -1)
        q = (w, -3)
        l = (a, -2)
        d = (w - a, -1)
        raw = 12 * (integral((l, d, u, (2 * v - w, 1)), b) - integral((l, d, t, t), b))
        raw += integral((q,) * 4, b) - integral((l,) * 4, b) - integral((d,) * 4, b)
        assert volume5(h, v, w, a, b) == 5 * raw


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_small()
    assert len(PROFILES) == 4
    for den, A, rows in PROFILES:
        for row in rows:
            print(f"1/{den} {row} slack={surplus(den, A, *row)}", flush=True)
        total = cost(den, A, rows)
        print(
            f"first failure >= {N - A + 1}, total rounded up {-(-total.numerator // total.denominator)}, budget {BUDGET}",
            flush=True,
        )
        assert total <= BUDGET
