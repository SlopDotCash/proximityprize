"""Exact controls for mca-near-rigidity.md. Standard Python 3."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n, P = 2**30, 2**128
bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
for den, e in zip((2, 4, 8, 16), (520093693, 792723457, 926941185, 1000341505)):
    t = n - e + 1
    d = n // den - 1
    s = F(t, n)
    h = t - d
    L = h * s // 10
    lam = L * s * s / 20
    assert lam > 4
    assert (2 * lam + 1) / h <= (s / 10) ** 2
    assert F(2 * L + 8, h) < s / 5 + s / 1000
    assert 16 * (2 * lam + 1) / s**2 + 4 / s + 1 + L + 3 < h
    assert s * 2**126 * F(29, 100) > 1 / (F(49, 100) * s) + 1
    print(
        "rate",
        den,
        "t",
        t,
        "s",
        s,
        "h",
        h,
        "L",
        L,
        "lambda",
        lam,
        "all saving",
        lam // 4,
    )
    for tag, q in [("BLS", bls), ("upper control", P**2 - 1)]:
        B = q // P
        N = q - n

        def slack(a, B=B, t=t, d=d, N=N):
            R = B + a
            b, r = divmod(R * t, n)
            J = n * b * (b - 1) // 2 + r * b
            return d * R * (R - 1) // 2 - J - a * N

        def max_a(test):
            lo, hi = 0, 2**27
            assert test(lo) and not test(hi)
            while hi - lo > 1:
                m = (lo + hi) // 2
                if test(m):
                    lo = m
                else:
                    hi = m
            return lo

        g = max_a(lambda a: slack(a) >= 0)
        g2 = max_a(lambda a, lam=lam, B=B: slack(a) > lam * (B + a) ** 2)
        assert g2 < g and g - g2 >= lam // 4
        print(
            tag,
            "g",
            g,
            "noncollinear ceiling",
            g2,
            "gain",
            g - g2,
            "direction degree",
            slack(g) // ((B + g) * (B + g - 1) // 2),
        )
    c = 2**27
    alpha = (d - F(t * t, n)) / 2
    assert alpha * (P + 2 * c + c * c) + n * (1 + c) // 2 < c * (P - n)
    assert 2 * alpha > 10**6
