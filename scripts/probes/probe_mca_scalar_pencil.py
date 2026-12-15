"""Exact scalar pencil restrictions at the last pair allowance."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
n, P = 2**30, 2**128
bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def J(R, m, t):
    b, r = divmod(R * t, m)
    return m * b * (b - 1) // 2 + r * b


for den, e in zip((2, 4, 8, 16), (520093693, 792723457, 926941185, 1000341505)):
    t = n - e + 1
    d = n // den - 1
    theta = F(n - t, n) ** 2
    cap = 8 // theta
    assert (cap + 1) * theta > 8 + F(1, 2**90)
    gamma = 8 // F(t, n) ** 2
    assert (gamma + 1) * F(t, n) ** 2 > 8 + F(1, 2**90)
    print("rate", den, "all beta cap", cap, "u cap 7", "gamma", gamma)
    for tag, q in [("BLS", bls), ("upper control", P**2 - 1)]:
        B = q // P

        def slack(a, beta=0, u=0, empty=0, B=B, t=t, d=d, q=q):
            R = B + a
            return (
                (d - u - beta) * comb(R, 2)
                - J(R, n - beta - empty, t - beta)
                - a * (q - n)
            )

        lo, hi = 0, 2**27
        while hi - lo > 1:
            m = (lo + hi) // 2
            if slack(m) >= 0:
                lo = m
            else:
                hi = m
        a = lo
        assert 0 <= slack(a) < q - n
        pairs = [
            (b, u) for b in range(cap + 1) for u in range(8) if slack(a, b, u) >= 0
        ]
        print(
            tag,
            "gamma",
            max(c for c in range(gamma + 1) if slack(a, empty=c) >= 0),
            "g",
            a,
            "beta",
            max(b for b, u in pairs),
            "u",
            max(u for b, u in pairs),
            "tradeoff",
            [
                (u, max(b for b, v in pairs if u == v))
                for u in sorted({v for _, v in pairs})
            ],
        )
        R = B + a + 1
        print(
            "same error shell test",
            d * comb(R, 2) - J(R, n - 1, t - 1) - (a + 1) * (q + 2 - n) < 0,
            "higher dimension",
            (d + 1) * comb(R, 2) - J(R, n, t) - (a + 1) * (q + 1 - n) < 0,
        )
        # One missing mark, degree k outsider, or arbitrary degree-k numerator with a common pole.
        b = (R * t - 1) // n
        assert slack(a + 1) + b < 0
        assert slack(a + 1) + (R - 1) + (a + 1) < 0
        # Uniform cap on all primitive deformations and all one-row extensions.
        if tag == "BLS":
            assert q - n - slack(a) > (d + 1) * (B + a) + 8
        R = B + a
        room = slack(a)
        m = R * t

        def loss(extra, m=m):
            def cost(mark_count):
                q0, b0 = divmod(mark_count, n)
                return n * comb(q0, 2) + q0 * b0

            return cost(m + extra) - cost(m)

        lo2, hi2 = 0, 128 * R
        while hi2 - lo2 > 1:
            mid = (lo2 + hi2) // 2
            if loss(mid) <= room:
                lo2 = mid
            else:
                hi2 = mid
        assert loss(lo2) <= room < loss(lo2 + 1)
        print(
            "full-list mean excess, times 1000, rounded above",
            (1000 * lo2 + R - 1) // R,
        )
