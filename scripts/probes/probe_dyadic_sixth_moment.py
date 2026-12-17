#!/usr/bin/env python3
"""Integer regressions for short odd powers and the sixth character moment.

The exact moment uses counts of triple products. No floating-point character
values or estimates of complex matrix ranks enter these checks.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt


def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def convolve(a, b, m):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i * j % m] += x * y
    return out


def weights(H):
    return {i: min(i, 2 * H - i) for i in range(1, 2 * H, 2)}


def energy(M, H):
    """Sum over primitive characters at each conductor, by two routes."""
    w = weights(H)
    N = H**2 // 2
    require(sum(w.values()) == N, M, H)
    c = convolve(convolve(w, w, M), w, M)
    require(sum(c.values()) == N**3)
    old = Fraction(1)
    q = 4
    while q <= M:
        v = Counter()
        for t, b in c.items():
            v[t % q] += b
        total = Fraction((q // 2) * sum(x * x for x in v.values()), N**6)
        # At conductor q the omitted imprimitive characters factor at q/2.
        # The primitive part is a sum of squares of differences.
        diff = sum((v[a] - v[a + q // 2]) ** 2 for a in range(1, q // 2, 2))
        require(total - old == Fraction((q // 4) * diff, N**6), M, q, H)
        require(total >= old)
        if H >= q:
            require(total == 1 or H % q != 0, q, H, total)
        # Use a base-two logarithm to bound the natural logarithm from above.
        factor = (1 + 3 * (q.bit_length() - 1)) ** 8
        bound = 8**6 * factor * (Fraction(q, H**3) + Fraction(q**3, H**6))
        require(total - old <= bound)
        old = total
        q *= 2
    return old - 1


def small():
    cases = 0
    both = set()
    for level in range(2, 9):
        M = 2**level
        for H in range(2, M // 2 + 1, 2):
            mom = energy(M, H)
            if H <= 8:
                w = Counter(
                    1 + a + b
                    for a, b in product(range(H), repeat=2)
                    if (a + b) % 2 == 0
                )
                require(w == weights(H))
                c = Counter()
                for a, b, d in product(w, repeat=3):
                    c[a * b * d % M] += w[a] * w[b] * w[d]
                require(
                    1 + mom
                    == Fraction(
                        M // 2 * sum(a * a for a in c.values()), sum(w.values()) ** 6
                    )
                )
            both.add(16 * mom <= 1)
            cases += 1
    require(both == {False, True})
    return cases


def finite():
    out = []
    for M, H in ((128, 8), (256, 16), (512, 32), (1024, 64), (2048, 128), (4096, 256)):
        a = energy(M, H)
        require(a > 0)
        s = isqrt(a.denominator // a.numerator)
        require(s * s * a <= 1 < (s + 1) ** 2 * a)
        out.append((M, 2 * H - 1, s))
    return out


def products():
    count = 0
    for e in range(1000):
        require(comb(e + 2, 2) ** 2 <= comb(e + 8, 8), e)
    for L in range(1, 24):
        for q in (4, 8, 16, 32, 64, 128):
            a = Counter(t % q for t in range(1, L + 1, 2))
            c = convolve(convolve(a, a, q), a, q)
            d = Counter(x * y * z for x, y, z in product(range(1, L + 1, 2), repeat=3))
            require(
                q * sum(v**2 for v in c.values())
                <= (q + L**3) * sum(v**2 for v in d.values())
            )
            count += 1
    return count


def scales():
    count = 0
    for ell in range(32, 1025):
        require(
            ell**6 <= 2 ** (ell - 1)
            and 3 * 49 + 8 * ell + 9 * (ell - 1).bit_length() <= 15 * ell,
            ell,
        )
    for s in (2**32, 2**32 + 1, 2**33 - 1, 10**12, 2**64, 2**127 + 99, 2**256):
        ell = (s - 1).bit_length()
        cube = 2**144 * s**8 * ell**9
        M = 1 << (((cube - 1).bit_length() + 2) // 3)
        require((M // 2) ** 3 < cube <= M**3)
        H = 2 * (M // (8192 * s))
        require(M <= 8192 * s * H and 4096 * s * H <= M)
        log_bound = 1 + 3 * (M.bit_length() - 1)
        require(log_bound <= 16 * ell)
        cost = s * s * 2**19 * log_bound**8 * (Fraction(M, H**3) + Fraction(M**3, H**6))
        require(cost <= 1 and Fraction(ell**6, s * 2**18) < 1)
        # Choose the smallest dyadic n above the real threshold on J.
        Jcube = 2**156 * s**14 * ell**9
        n = 1 << (((Jcube - 1).bit_length() + 2) // 3)
        require((n // 2) ** 3 < Jcube <= n**3 and n % M == 0)
        require((M // 2 * 4 * s * s) ** 3 < Jcube)
        r = (s + 7) // 8
        for d in (2, 4, 8, 16):
            k = n // d
            eta = Fraction(M * (n - k - s - 1), n) - 24 * s * s
            rho = Fraction(1, d)
            require(eta > 0 and s <= M // 2 and n >= 512 * (s + 2) ** 2)
            require(128 * s <= n and 128 * (1 - eta / ((1 - rho) * M)) <= 1)
            require(Fraction(3 * s, r) * 2 * s * H / (rho * M) <= Fraction(768, 4096))
            require(3 * s // 16 - s // 8 > 5 and 8 * r >= s)
            count += 1
    return count


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    print("exact sixth moments", small())
    print("M, last odd exponent, largest s passing", finite())
    print("triple product checks", products())
    print("rate and scale checks", scales())


if __name__ == "__main__":
    main()
