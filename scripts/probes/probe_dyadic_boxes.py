#!/usr/bin/env python3
"""Finite regressions for the dyadic box inequality and fifth-root scales.

Uses the standard library. Checks stay active under -O. The argument for
all fields and lengths is in docs/research/proximity-gap/dyadic-boxes.md.
"""

import argparse
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, isqrt, prod
from random import Random


def require(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def ceilroot(n):
    return isqrt(n - 1) + 1


def separated(p, xi, D, Q):
    sums = {0}
    for j in range(D):
        z = pow(xi, j, p)
        sums = {(a + b * z) % p for a in sums for b in range(Q)}
    return len(sums) == Q**D


def profile(p, xi, D, Q, x, y, t):
    """Construct every set at each required radius without assuming properness."""
    full = frozenset(range(p))

    def add(a, b):
        if len(a) + len(b) > p:
            return full  # a and z-b must meet for each z
        return frozenset((u + v) % p for u in a for v in b)

    def rot(a, k):
        c = pow(xi, k, p)
        return frozenset(u * c % p for u in a)

    def box(vec):
        @cache
        def values(r):
            a = frozenset({0})
            for u in vec:
                if u == 0:
                    continue
                if 2 * r + 1 >= p:
                    return full
                a = add(a, frozenset(i * u % p for i in range(-r, r + 1)))
            return a

        return values

    U, V = box(x), box(y)
    T = D * D * Q * t
    w = 0
    while Q**w < len(V(D * t)):
        w += 1

    def check(A, d, u, v):
        a, b = A(u), A(v)
        require(rot(a, d) == a and rot(b, d) == b, "period", d)
        mass = prod(len(rot(a, i) & V(u)) for i in range(d))
        if d == 1:
            if len(a) > 1:
                require(len(b) >= Q**D, "digits", len(b), Q, D)
            return mass, len(b), int(len(a) > 1)
        e = d // 2

        @cache
        def plus(r):
            return add(A(r), rot(A(r), e))

        @cache
        def meet(r):
            return A(r) & rot(A(r), e)

        for i in range(e):
            left = rot(a, i) & V(u)
            right = rot(a, i + e) & V(u)
            counts = {}
            for z in left:
                for z2 in right:
                    key = (z + z2) % p
                    counts[key] = counts.get(key, 0) + 1
            require(counts.keys() <= rot(plus(2 * u), i) & V(2 * u), "sum", d)
            require(
                max(counts.values()) <= len(rot(meet(2 * u), i) & V(2 * u)), "fiber", d
            )
        require(len(plus(v // 2)) * len(meet(v // 2)) <= len(b) ** 2, "reverse", d)
        m1, c1, k1 = check(plus, e, 2 * u, v // 2)
        m2, c2, k2 = check(meet, e, 2 * u, v // 2)
        require(mass <= m1 * m2 and c1 * c2 <= len(b) ** d, "tree", d)
        return m1 * m2, c1 * c2, k1 + k2

    m, c, k = check(U, D, t, D * T)
    direct = prod(len(rot(U(t), a) & V(t)) for a in range(D))
    require(direct <= m <= Q ** (w * k), "intersection product")
    require(Q ** (D * k) <= c <= len(U(D * T)) ** D, "leaf size product")
    require(direct <= len(U(D * T)) ** w, "finite-set inequality")
    return k


def trees():
    rng = Random(260107)
    cases = 0
    active = set()
    for p, xi, D, Q in (
        (5, 2, 2, 2),
        (17, 2, 4, 2),
        (257, 2, 8, 2),
        (41, 9, 2, 3),
        (97, 22, 2, 4),
    ):
        require(pow(xi, D, p) == p - 1, "order", p, xi)
        require(separated(p, xi, D, Q), "digit separation", p, xi, D, Q)
        for a in range(18):
            x = tuple(rng.randrange(p) for _ in range(a % 4))
            y = x if a % 2 else tuple(rng.randrange(p) for _ in range((a + 1) % 4))
            active.add(profile(p, xi, D, Q, x, y, 1 + a % 3))
            cases += 1
    require(0 in active and max(active) > 1, active)
    require(not separated(17, 2, 4, 3), "negative control")
    return cases, sorted(active)


def shifts():
    """Exhaust equal and independent short witnesses for concrete prime fields."""
    cases = 0
    rng = Random(112811)
    for p, xi, D, Q in ((5, 2, 2, 2), (17, 2, 4, 2), (257, 2, 8, 2), (65537, 2, 16, 2)):
        require(separated(p, xi, D, Q), "digits", D)
        for i in (0, 1, 2, 3):
            for _ in range(10):
                x = tuple(rng.randrange(p) for _ in range(i))
                y = tuple(rng.randrange(p) for _ in range(i))

                def val(b, v):
                    return sum(c * a for c, a in zip(b, v)) % p

                pairs = {
                    (val(b, x), val(b, y)) for b in product(range(-Q, Q + 1), repeat=i)
                }
                u, v = {a for a, _ in pairs} - {0}, {a for _, a in pairs} - {0}
                ratios = {b * pow(a, -1, p) % p for a, b in pairs if a and b}
                hits = {
                    a for a in range(D) if any(z * pow(xi, a, p) % p in v for z in u)
                }
                same = {a for a in range(D) if pow(xi, a, p) in ratios}
                require(same <= hits)

                def cost(r):
                    h = 0
                    while Q**h < (2 * r + 1) ** i:
                        h += 1
                    return h

                require(
                    len(hits) <= cost(D * Q**2) * cost(D**3 * Q**3), "shift count", p, i
                )
                cases += 1
    return cases


def fifth_root_scales():
    cases = 0
    for s in range(2, 40):
        R = factorial(s + 1) * prod(comb(s, i) for i in range(s + 1))
        A = 4 * s * R
        require(A.bit_length() <= 3 * s * s and 2 * s * R * A + 1 < (A + 1) ** 2, s)
    for s in (2**16, 2**16 + 1, 81000, 2**24 - 1, 2**32, 2**53 + 101, 2**64):
        M = 1 << ((2**40 * s**3 - 1).bit_length())
        D = M // 2
        J = 2**44 * s**5
        # Round the length up independently of the real-valued field scale.
        n = 1 << (64 * J - 1).bit_length()
        r = (s + 2999) // 3000
        h = ceilroot(M * s)
        require(n >= 2**130 and n % M == 0 and M >= 2**40 * s**3 and D < 2**40 * s**3)
        require(
            3 * D**3 < 2 ** (122 + 9 * s.bit_length())
            and 122 + 9 * s.bit_length() <= s * s
        )
        require(D * 4 * s * s < J and s <= D)
        for d in (2, 4, 8, 16):
            k = n // d
            rho = Fraction(1, d)
            eta = Fraction(M * (n - k - s - 1), n) - 24 * s * s
            require(eta > 0 and s + 2 <= n - k and 2 * s * s <= n)
            require(2 * s * (1 - eta / ((1 - rho) * M)) <= 1)
            require(Fraction(3 * s, r) * s * h / (rho * M) <= Fraction(1, 2), s, d)
            require(512 * (s + 2) ** 2 <= n and s >= 7 * 6000)
            require((2**24 * s) ** 5 >= 6000**5 * n)
            cases += 1
    return cases


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    print("finite sets and active counts", trees())
    print("coefficient witness comparisons", shifts())
    print("fifth-root scale checks", fifth_root_scales())


if __name__ == "__main__":
    main()
