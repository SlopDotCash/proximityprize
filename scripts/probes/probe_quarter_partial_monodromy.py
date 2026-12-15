"""Exact comparisons and an independent cycle-type check for the degree-51 case."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import gcd, prod

D = 10179211
K = 2**28
for s in [5, 6]:
    for b in range(18, 22):
        delta = 2**b
        degrees = [
            q for q in range(1, K // delta + 1) if 0 < 3 * (K - s * q * delta) <= D
        ]
        assert all(q >= 42 for q in degrees)
        if s == 5:
            assert all(q >= 102 or (q == 51 and delta == 2**20) for q in degrees)
        print(s, b, degrees)
        if b == 21:
            assert not degrees

assert all((t - 3) * (42 - 4 * t) > 6 for t in range(4, 10))
alpha = F(27, 100)
assert 4 * alpha - 3 * alpha**2 + (1 - alpha) / (20 * alpha) < 1
assert 4 - 6 * alpha - F(16, 20) > 0
assert F(K - F(D, 3), 4) > 6 * 2**20 + 3 * D
assert 31 * K > 750 * D + 1281 * 2**19
assert 1 + F(13**2, 50) < 5
delta = 2**20
excess = F(50, 3) * (51 + 6 + 8 + F(3 * (D - 3 * delta), delta)) - 1400
assert excess < 19
assert prod(1 - F(1, p) for p in (2, 3, 5, 7, 11, 13)) > F(1, 6)
assert 16 - F(14, 6) + F(34, 6) > 19


# Alternative exact finite verification using all possible small-index branches.
# J <= cost + 14/2 < 26, since only an involution can contribute u = 14.
def branches(j, k=1):
    if j == 0:
        yield ()
    for i in range(k, j + 1):
        for tail in branches(j - i, i):
            yield (i + 1,) + tail


options = set()
for j in range(1, 26):
    for cycles in branches(j):
        m = sum(cycles)
        if m > 51:
            continue
        # E u^2 = sum_{i,k} (ik-i-k+gcd(i,k)) over moved cycles.
        z = sum(i * k - i - k + gcd(i, k) for i in cycles for k in cycles)
        cost = z - 14 * j
        if not 0 <= cost < 19:
            continue
        d = 1
        for i in cycles:
            d *= i // gcd(d, i)
        if all(
            (u := sum(i for i in cycles if a % i)) > 14 or (u == 14 and 2 * a == d)
            for a in range(1, d)
        ):
            options.add((j, cost))
assert options == {(7, 0), (8, 16), (10, 10), (12, 12), (14, 14)}
print("excess bound", excess, "branch options", sorted(options))
