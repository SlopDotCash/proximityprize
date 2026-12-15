"""Exact integer inequalities. No nonstandard packages."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n, P = 2**30, 2**128
q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = q // P


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def caps(n, k, t, r=40):
    e = n - t
    h = t - k + 1
    a = F(e, h)
    b = F(t, h)
    AC = AL = MC = ML = 1
    for v in range(1, r + 1):
        AC = ceil(1 + a * AC)
        AL = ceil(1 + b * AL)

        # 2x <= r+sqrt(r²+4u), round up by an exact integer test
        def root(s, u):
            z = s * s + 4 * u
            y = ceil((s + isqrt(floor(z)) + 1) / 2)
            while (y - 1) * 2 >= s and (y - 1) ** 2 - s * (y - 1) >= u:
                y -= 1
            assert 2 * y >= s and y * y >= s * y + u
            return y

        MC = min(
            ceil((1 + a) * MC) if v > 1 else e + 1, root(e + 2 + a * MC, a * MC**2)
        )
        ML = min(ceil((1 + 2 * b) * ML), max(ML, root(v + 2 + 2 * b * ML, -b * ML**2)))
        yield v, AC, AL, MC, ML


for rate, t in [(2, 553650416), (4, 281018368), (8, 146800640), (16, 73400320)]:
    k = n // rate
    rows = list(caps(n, k, t, 60))
    assert [next(v[0] for v in rows if v[i] > B) for i in range(1, 5)] == {
        2: [26, 26, 21, 22],
        4: [22, 29, 18, 24],
        8: [21, 36, 17, 29],
        16: [18, 36, 15, 29],
    }[rate]
    assert (
        rows[2][1:]
        == {
            2: (30780, 37056, 532428311151, 287626),
            4: (254080, 11994, 3246994771905, 89917),
            8: (407083, 1786, 5167799289500, 13128),
            16: (4045120, 1786, 25608734438242, 13128),
        }[rate]
    )
    print(
        "rate",
        rate,
        "t",
        t,
        "affine dimension thresholds",
        *(next(v[0] for v in rows if v[i] > B) for i in range(1, 5)),
    )
    for v in (1, 2, 3, 4, 5, 10, 15, 20):
        print(
            v,
            "caps",
            *rows[v - 1][1:],
            "degree powers",
            *[((B // a) + 1).bit_length() - 1 for a in rows[v - 1][1:]],
        )
    ell = t - k
    j = next(v[0] for v in rows if ell * (1 + v[4]) > B)
    assert j == {2: 18, 4: 19, 8: 23, 16: 24}[rate]
    print(
        "required moving-locator kernel",
        j,
        "ell",
        ell,
        "last excluded",
        ell * (1 + rows[j - 2][4]),
    )
    assert 2**108 * rows[2][4] <= B
