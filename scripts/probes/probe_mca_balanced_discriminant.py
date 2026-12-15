"""Refined half-rate contact costs. Run with assertions enabled."""
from fractions import Fraction as F
from math import ceil
from unittest.mock import patch

import probe_mca_separant_discriminant as cert
from probe_mca_pooled_degrees import B, D, k, n
import probe_mca_pooled_degrees as base

A = 731365200
ETA = [F(".20")] * 4 + [F(".1664"), F(".1536"), F(".1343"), F(".138")]


def scale(r):
    return 734711000 if 4 <= r <= 6 else A


def signed():
    def index(*caps):
        box, rows = base.space(*caps)
        return base.count(box + [(1, caps[2])], rows + [(base.r - base.index).b()])

    profiles = [
        (2, 3, 778),
        (3, 3, 758),
        (4, 3, 737),
        (5, 4, 715),
        (6, 5, 695),
        (7, 5, 670),
        (9, 7, 765),
        (10, 8, 740),
        (11, 8, 715),
    ] + [(8, 6, a) for a in [749, 748, 746, 742]]
    m = 20000
    for d, b, slope in profiles:
        folded = 0
        if d < 8:
            w = 4
            big = (10**9, 27250, 9700, 2100)
        elif d == 8:
            w = 3
            folded = [749, 748, 746, 742].index(slope)
            big = (
                10**9,
                27111,
                11709,
                1840,
                4929,
                [35200, 35000, 34250, 33600][folded],
            )
        else:
            w = 3
            big = (10**9, 27250, 12000, 2300, 4800)
        N, J = base.moments(*big)
        I = index(*big)
        margins = []
        for h in (d, 660):
            small = tuple(
                u - v
                for u, v in zip(
                    big, [h, d, w, 1, 2, 8 + folded][: len(big)], strict=True
                )
            )
            N0, J0 = base.moments(*small)
            gain = 2 * (I - index(*small) - w * N0)
            dim = N - N0
            assert dim > 0 and gain > 0 and N0 >= slope * dim
            extra = (32 if folded == 2 else 24) if d == 8 else 0
            contact = slope - extra
            for g in range(d + w + 1):
                for rep in (0, 6) if extra else (0,):
                    q = m + contact * (b - g) + extra * (3 - rep)
                    gap = base.rank(q, *big) - base.rank(q - g, *small)
                    assert q > 0 and gap >= 0
                    val = (
                        gain
                        + dim * ((m + b * contact + 3 * extra) * A - contact * (A - D))
                        + (N0 - slope * dim) * D * max(d, 4)
                        - D * (J - J0)
                        - n * gap
                        + dim * extra * (D + A * (g - rep - 1 + F(".138")))
                    )
                    margins.append((val // (m * dim), g, h, rep))
                    assert val > 0, (w, d, slope, h, g, rep, val)
        print("signed", w, d, slope, min(margins), flush=True)


def stages():
    for name, m, H, W, L, tail, corners in [
        ("Primary", 68, 2100, 38, 10, (21, 18, 35, 116), []),
        (
            "Bridge",
            84,
            2250,
            46,
            12,
            (26, 22, 43, 143),
            [(1401, 1, 3), (60, 60, 3), (6, 6, 17)],
        ),
        ("Early", 170, 5100, 95, 23, (), [(661, 1, 3), (26, 26, 3), (3, 3, 9)]),
        ("Middle", 1400, 400000, 784, 196, (), [(2, 2, 5), (14, 14, 3)]),
        ("Last", 6000, 30000000, 3360, 840, (), [(8, 8, 4), (12, 12, 3)]),
    ]:
        V = (m * A - 1) // D
        N, J, R = (base.small if tail else base.ordinary)(m, H, V, W, L, *tail)
        assert N == base.pop(H, V, W, L, *tail)
        net = m * A * N - D * J - n * R
        losses = [0]
        for h, d, w in corners:
            loss = 0
            for r in range(1, min(L, W // w, H // h) + 1):
                v = (
                    m * A
                    - 1
                    - D * r * (max(d, 4) if name == "Bridge" else d)
                    - (r - 1) * (A - D)
                ) // D
                shift = tuple(
                    z - r * y
                    for z, y in zip(tail, (2, 1, 3, d)[: len(tail)], strict=True)
                )
                loss += (A - D) * base.pop(H - r * h, v, W - r * w, L - r, *shift)
            losses.append(loss)
        print(name, V, net - max(losses), flush=True)
        assert net > max(losses)


def prices():
    theta = F(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    factor = 4 * k**3 + 2 * b2
    a, b, c = 2100, 92, 40
    v = b * (2 * a - b)
    lower = ceil(
        24 * a
        + v * b1
        + (3 * c * (v - a * c) + c**3) * b2
        + factor * (3 * c * c * (v - a * c) + F(7 * c**4, 8))
    )
    z = (1400, 59, 16)
    with patch.multiple(base, A=A, factor=factor):
        prefix = lower + sum(
            base.charge(y, u)
            for y, u in [
                ((2100, 92, 38), (2250, 114, 46)),
                (z, z),
                (z, (5100, 231, 95)),
                ((660, 25, 8), (400000, 1907, 784)),
            ]
        )
        amounts = [
            base.charge((660, 13, 4), (30000000, 8174, 3360)),
            base.plain((659, 6, 2), (10**9 + 659 * 2100, 39850, 11800)),
            base.plain((659, 10, 1), (10**9 + 659 * 2300, 50250, 12000)),
            base.plain((659, 6, 1), (4 * 10**10 + 659 * 18, 16484 + 6 * 18, 5532)),
        ]
    print(
        "prices",
        prefix,
        amounts,
        prefix + max(amounts),
        "first failure at least",
        n + 1 - A,
    )
    assert prefix + max(amounts) < B


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions to check these certificates")
    with patch.multiple(cert, A=A, ETA=ETA, scale=scale):
        cert.discriminant()
        assert 6 * F(D, A) - F(17, 4) > F(".138")
        prices()
        stages()
        signed()
        cert.tensor()
