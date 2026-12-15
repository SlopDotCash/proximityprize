"""Exact arithmetic for the conditioned BLS half-rate split families."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
n = 2**30
k = n // 2
d = k - 1
t = 553650438
s = F(t, n)
R = q // 2**128 + 56921200
M = F(882, 1000) * R
nu = F(120786, 1000000)
b, r = divmod(R * t, n)
slack = d * comb(R, 2) - n * comb(b, 2) - r * b - (R - q // 2**128) * (q - n)
assert 2 * slack + F(n, 4) < nu * R**2
assert slack < F(118, 1000) * R * b
for cutoff, count in [(864, 1), (780, 2), (650, 37)]:
    z = F(cutoff, 1000)
    assert z * F(882, 1000) > s
    assert count * (z - s) ** 2 > nu
    if cutoff != 650:
        assert 2 * s - F(1, R) > 2 * count * z * (z - s)
    else:
        assert count * (z * F(882, 1000) - s) ** 2 > nu
for a, target in [(128, 102), (256, 79), (384, 55), (500, 33)]:
    # p^a+(1-p)^a <= max(p,1-p)^(a-1)
    bad = (
        F(864, 1000) ** (a - 1)
        + 36 * F(780, 1000) ** (a - 1)
        + n * F(650, 1000) ** (a - 1)
    )
    good = (F(879, 1000) * (1 - 1 / M)) ** a - bad
    low = M * good - comb(a, 2)
    print(
        "anchors",
        a,
        "target",
        target,
        "common neighbors log floor",
        (low // 1).bit_length() - 1,
        "after cleaning",
        ((low // 1) - d * comb(a, 2)).bit_length() - 1
        if low > d * comb(a, 2)
        else None,
    )
    assert low > 2**target
    if a <= 384:
        assert low > 2**target + d * comb(a, 2)
# All claims involving q use the given BLS scalar modulus as prime.
assert (q - 1) % n == 0
a, b = 500, 2**128
for m in (2**29, 2**28):
    forbidden = (a + b) * (1 + n * (m - 1)) + a * (m - 1) ** 2 * (comb(a, 2) + a * b)
    assert forbidden < q
    print("shift", m, "forbidden count bit length", forbidden.bit_length())
assert 2 * t - n == 33559052 < 2**28
assert n < 64 * (t - k)
assert 64 * (2 * n) ** 3 < 2**102 and 64 * (2 * n) ** 2 < 2**79
# Derivative certificate
A, B, C, r = 2**19, 2**10, 2**11, 2**19
m = 2**29
D = A - 1 + n * (B - 1) + m * (C - 1)
assert A <= n and A * B <= m and D < q and r < q
assert A * B * C > r * (A + r - 1)
print("stepanov degree", D, "root cap", D // r)
assert D // r == 4191232 < 2**22 < 2 * t - n

# Fixed radius with exceptionally small normalized pair slack.
t2, g2 = 597500238, 46276840
assert n - t2 == 476241586
R2 = q // 2**128 + g2


def residual(size):
    base, left = divmod(size * t2, n)
    return (
        d * comb(size, 2)
        - n * comb(base, 2)
        - left * base
        - (size - q // 2**128) * (q - n)
    )


lam = residual(R2)
assert 0 <= lam < F(565, 10**11) * R2**2
assert residual(R2 + 1) < 0
eta = F(11, 10**9)
assert lam < eta * R2 * (R2 * t2 // n)
M0 = (1 - eta) * R2
eps = F(11, 10**5)
assert 2 * lam + F(n, 4) < eps**2 * R2**2
assert F(2, 5) < F(t2, n) - eps - eta < F(t2, n) + eps + eta < F(3, 5)
loss = F(12, 10**9)
assert 1 / M0 + 2 * lam / M0**2 < loss
assert n % 64 == 0 and 0 < (n // 64) * loss < 1
assert (1 - (n // 64) * loss) ** 64 > F(1, 2**21)
assert 256 <= n - 1 and n * F(3, 5) ** 256 < F(1, 2**100)
clean = M0 * (F(1, 2**21) - F(1, 2**100)) - (d + 1) * comb(n, 2)
assert clean > 2**105
print(
    "fixed test", n - t2, "anchors", n, "clean log floor", (clean // 1).bit_length() - 1
)
