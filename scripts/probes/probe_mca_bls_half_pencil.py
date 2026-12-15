"""Exact controls for BLS half rate using the stronger minimum agreements."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
n, P = 2**30, 2**128
q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = q // P
N = q - n
d = n // 2 - 1


def J(R, m, t):
    b, r = divmod(R * t, m)
    return m * comb(b, 2) + r * b


for t, g, noncol in (
    (553648173, 56921728, 56916521),
    (553648181, 56921727, 56916519),
    (553650416, 56921205, 56915996),
    (553650438, 56921200, 56915991),
):
    s = F(t, n)
    h = t - d
    L = h * s // 10
    lam = L * s * s / 20
    assert (2 * lam + 1) / h <= (s / 10) ** 2
    assert F(2 * L + 8, h) < s / 5 + s / 1000
    assert 16 * (2 * lam + 1) / s**2 + 4 / s + 1 + L + 3 < h
    assert s * 2**126 * F(29, 100) > 1 / (F(49, 100) * s) + 1

    def slack(a, beta=0, u=0, empty=0, t=t):
        R = B + a
        return (d - u - beta) * comb(R, 2) - J(R, n - beta - empty, t - beta) - a * N

    assert slack(g) >= 0 > slack(g + 1)
    assert slack(noncol) > lam * (B + noncol) ** 2
    assert slack(noncol + 1) <= lam * (B + noncol + 1) ** 2
    R = B + g
    assert N - slack(g) > (d + 1) * R + 8
    print(
        "t", t, "g", g, "noncol", noncol, "ratio lambda", F(slack(g) * 10**6, R**2) // 1
    )
    if t == 553650416:
        assert F(348233, 10**6) < F(slack(g), R**2) < F(348234, 10**6)
        assert max(slack(g, beta=3), slack(g, u=1), slack(g, empty=3)) < 0
        assert slack(g) < F(676, 1000) * R * (R * t // n)
    if t == 553650438:
        assert F(45741, 10**6) <= F(slack(g), R**2) < F(45742, 10**6)
        assert max(slack(g, beta=1), slack(g, u=1), slack(g, empty=1)) < 0
        assert 2 * slack(g) + n < F(3476, 10000) ** 2 * R**2
        assert F(168, 1000) < s - F(3476, 10000)
        assert s + F(3476, 10000) < F(864, 1000)
        assert slack(g) < F(118, 1000) * R * (R * t // n)
        print("zero defects, mean excess < 0.118, all marks in (0.168,0.864)")
        assert 16 * slack(g) < R * (R - 8)
        assert R * t // n > R // 8
        assert 2 * slack(g) < F(121, 1000) * R * (R - 1)
M = F(882, 1000) * R
for a in (128, 256, 384, 500):
    lower = M * (F(879, 1000) * (M - 1) / M) ** a - comb(a, 2)
    print("fully split complete bipartite rows", a, (lower // 1).bit_length() - 1)
    assert lower > 2 ** {128: 102, 256: 79, 384: 55, 500: 33}[a]
