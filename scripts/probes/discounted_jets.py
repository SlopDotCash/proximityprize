"""Exact checks for discounted interpolation in discounted-jets.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from fractions import Fraction as F

n = 2**30


# Taylor with decreasing geometric tail. Arguments here are all positive.
def expbound(x):
    assert 0 < x <= 25
    z = a = F(1)
    for i in range(1, 111):
        a *= x / i
        z += a
    return z, z + a * x / (111 - x)


def up(x):
    return expbound(x)[1]


def dn(x):
    return expbound(x)[0]


def discounted(s, L, c, cap):
    b = 10**14
    R = F(n // 2 - 1, n)
    p = F("0.69315")
    lam = F(1, b)
    L, c = F(L), F(c)
    assert all((x * b).denominator == 1 for x in (L, p, c))
    # Z=(exp(1/b)-1)*theta/(1-theta); exp(x)-1 <= x/(1-x)
    Z = (up(L) - 1) / (s * (1 - lam) * (1 - s * lam / 2))
    assert Z < F(1, 4)
    assert 1 / dn(p + c) < R * (1 - Z)
    neg = 1 / dn(p) + 1 / dn(p + c) - 1
    assert neg < 0
    # P[d>6b] <= exp(-6/(Z+1/b))
    assert 6 / (Z + lam) >= 24 and dn(F(24)) > 10**10
    # E[w]/b lower bound via logarithmic derivative of C_t
    w = s * (1 - s * lam - (L - 6) / (dn(L - 6) - 1) - F(1, 10**10))
    delta = F(3, 256)
    margin = delta * (L - c) - p - R * c - neg * (1 - lam) + w / n
    assert margin > F(63 if s == 524200000 else 755, 10**6)
    # Chernoff at eta=1/2000, cutoff W/b=(1+eta)(s+1)
    eta = F(1, 2000)
    tail = (s + 1) * (eta**2 - eta**2 / (2 * (1 - eta)))
    assert tail > 48
    assert F(1, 10**20) * L < margin
    assert (1 + eta) * (s + 1) <= cap * (L - c)
    print(
        "positive discounted",
        s,
        "m",
        int((L - c) * b),
        "v",
        int(L * b),
        "W/m <=",
        cap,
        "Z upper ppm",
        int(10**6 * Z) + 1,
        "margin lower ppm",
        int(margin * 10**6),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert F(549453955 - (n // 2 - 1), n) >= F(3, 256)
    assert dn(F(24)) ** 2 > 10**20
    discounted(524200000, "18.05", "0.142", 29287000)
    discounted(529000000, "18.53", "0.238", 28935000)
