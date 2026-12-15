"""Independent small-integer replay of the three-slot prime-field profiles.

Run python3 -B scripts/probes/probe_triangular_three.py.  Uses only the Python standard library.
This check uses independent integer arithmetic.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from fractions import Fraction
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
INPUTS = [
    (536870912, 728889044, 104, 59, 140, 19, 22397581, 24049219478530420),
    (268435456, 482487959, 99, 79, 176, 26, 39706784, 42634834881060429),
    (134217728, 319778258, 96, 94, 226, 31, 56060180, 60194160270769308),
    (67108864, 213015647, 92, 107, 290, 35, 69723212, 74864729503612089),
]


UPPER = [
    (536870912, 728822731, 106, 61, 143, 20, 25399641, 27272656909453285),
    (268435456, 482395868, 101, 80, 180, 26, 42980553, 46150017409111546),
    (134217728, 319710131, 98, 95, 231, 31, 60470194, 64929376746529708),
    (67108864, 212956960, 94, 110, 295, 36, 78625550, 84423541539025654),
]


def strip(m, k, n):
    r = min(n, (m + k - 1) // k)
    return r * m - k * (r * (r - 1) // 2)


def bound(k, A, m, W, V, c, R, S, budget):
    assert c == W // 3 and V >= W
    total = source = 0
    for a in range(W // 3 + 1):
        for j in range((W - 3 * a) // 2 + 1):
            for i in range(W + 1 - 3 * a - 2 * j):
                z = W - i - 2 * j - 3 * a
                d = min(3 * z, z + i + j, (6 * z + 3 * i) // 4)
                x = i + j + a
                n = V + 1 - x
                p = min(n, (d + 2) // 3)
                total += strip(m, 4, p) + strip(max(m - d - p, 0), 1, n - p)
                source += n * m * A - (k - 1) * (x + V) * n // 2
    assert m * A > (k - 1) * V and source == S and total == R and N * R < S

    def incidence(r):
        return prod(Fraction(N - k + i, A - k + i) for i in range(1, r + 1))

    charge = incidence(3) * sum(
        j * (1 + 2 * k * (j - 1)) ** 3 for j in range(V - c + 1, V + 1)
    )
    charge += incidence(2) * sum(
        j * (1 + 2 * k * (j - 1)) ** 2 for j in range(1, V + 1)
    )
    assert charge <= budget
    print(
        "1/" + str(N // k),
        N - A + 1,
        R,
        S,
        S - N * R,
        budget - (-(-charge.numerator // charge.denominator)),
    )


if __name__ == "__main__":
    print("rate, first failure >=, rank, source, surplus, charge slack")
    for title, budget, table in (("BLS", B, INPUTS), ("2^255", 2**127, UPPER)):
        print("Prime lower bound", title)
        for profile in table:
            bound(*profile, budget)
