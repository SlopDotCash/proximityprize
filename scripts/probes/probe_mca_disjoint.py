"""Rational verification of a globally disjoint rectangle at the BLS half-rate point."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
n = 2**30
k = n // 2
d = k - 1
t = 597500238
g = 46276840
R = q // 2**128 + g
u, v = divmod(R * t, n)
slack = d * R * (R - 1) // 2 - n * u * (u - 1) // 2 - u * v - g * (q - n)

# True hits and exact rows
assert 0 < 2 * n * slack < F(12116, 1000) * R * R
assert F(slack, u) < F(11, 10**9) * R
M0 = F(999999989, 10**9) * R
assert F(1, 1000) ** 2 > F(2 * slack, R**2) + F(n, 4 * R**2)
assert (F(t, n) + F(1, 1000)) * R < F(56, 100) * M0
assert (1 - F(t, n) + F(1, 1000)) * R < F(56, 100) * M0

density_loss = F(12116, 1000)
assert n / M0 + 2 * n * slack / M0**2 < density_loss
cut = F(99, 100) * M0
avg = 2 * n * slack / (cut * M0) + 2 * n**2 * d * g * R / cut**2
assert avg < F(1224, 100)
# For C = (1-loss/n), C^(n/2^16) >= 1-loss/2^16 by Bernoulli.
assert n % 2**16 == 0 and 0 < density_loss < 2**16
bound = (1 - density_loss / 2**16) ** (2**16)
# Operational losses from small degree, unanimous columns, repeats, and internal collisions
assert F(99, 100) ** 100 < F(1, 2) and n > 200 * 100
assert F(56, 100) ** 2 < F(1, 2) and n - 1 > 230 * 2
loss = F(2 * R, 2**200) + (1 + d) * (n * (n - 1) // 2)
count = M0 * bound / (1 + avg) - loss
assert count > F(3, 2) * 2**105
print("globally disjoint neighbors at least", int(count))
