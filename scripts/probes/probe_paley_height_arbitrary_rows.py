#!/usr/bin/env python3
"""Finite identities for Paley rows against Farey fractions.

Use integer coefficient vectors for phases in the cyclic group of order seven.
No character sum estimate or analytic bound is inferred from these tests.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from math import gcd, isqrt


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def mobius(n):
    value = 1
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            value = -value
    return -value if n > 1 else value


def lift(p, x):
    def candidate(b):
        a = (x * b + p // 2) % p - p // 2
        return max(abs(a), b), a, b

    r, a, b = min(candidate(b) for b in range(1, p))
    check(gcd(a, b) == 1 and (a - b * x) % p == 0, p, x, a, b)
    return r, a, b


def intervals(h, seed):
    for d in range(1, h + 1):
        start = 1 + (d * d + seed) % d
        yield d, range(start, 1 + d - (seed + d) % 2)


def check_endpoints(p, x, h, chi):
    """Recover the primitive sum after the changes of variables k,g,t,j."""
    r, a, b = lift(p, x)
    left = right = strata = 0
    for d, interval in intervals(h, x):
        weight = (-1) ** d
        for c in interval:
            if gcd(c, d) == 1:
                left += weight * chi[(x - c * pow(d, -1, p)) % p]
        for k in range(1, d + 1):
            if d % k:
                continue
            g = gcd(d // k, b)
            t, modulus = d // (k * g), b // g
            n = h // (k * g)
            check(gcd(t, modulus) == 1, p, x, d, k)
            for sign in (-1, 1):
                actual = [sign * (a * t - modulus * c)
                          for c in range(1, d // k + 1)
                          if c * k in interval and sign * (a * t - modulus * c) > 0]
                if not actual:
                    continue
                low, high = 2 * min(actual) - 1, 2 * max(actual) + 1
                recovered = [j for j in range(1, 2 * r * n + 1)
                             if low < 2 * j < high and (j - sign * a * t) % modulus == 0
                             and gcd(j, modulus) == 1]
                check(sorted(actual) == recovered, p, x, d, k, sign)
                scalar = weight * mobius(k) * chi[(b * d * k * g * sign) % p]
                right += scalar * sum(chi[j % p] for j in recovered)
                strata += 1
    check(left == right, p, x, left, right)
    return strata


def check_shifted(p, x, y, h, chi):
    """Check Möbius inversion and twisted translations as exact group-ring sums."""
    left, right = [0] * 7, [0] * 7
    for d, interval in intervals(h, x + y):
        freq = d * d + 1
        for c in interval:
            if gcd(c, d) == 1:
                left[(d + freq * c) % 7] += chi[(x - (c + y) * pow(d, -1, p)) % p]
        for m in range(1, d + 1):
            if d % m:
                continue
            yp, dp = y * pow(m, -1, p) % p, d // m
            for cp in range(1, dp + 1):
                if m * cp in interval:
                    term = chi[(cp + yp - x * dp) % p] * chi[-dp % p]
                    right[(d + freq * m * cp) % 7] += mobius(m) * term
    check(left == right, p, x, y, left, right)

    a_max = max(1, h - 1)
    omega = Counter()
    direct, shifted = [0] * 7, [0] * 7
    for a in range(1, a_max + 1):
        inv = pow(a, -1, p)
        for d, interval in intervals(h, x + y):
            freq = d * d + 1
            for c in range(1, h + 1):
                z = (c + y - x * d) * inv % p
                omega[z] += 1
                if c not in interval:
                    continue
                for j in range(1, 4):
                    idx = (d + freq * (c + a * j)) % 7
                    direct[idx] += chi[(x - (y + c + a * j) * pow(d, -1, p)) % p]
                    idx = (d + freq * c + freq * a * j) % 7
                    shifted[idx] += chi[(-d * a) % p] * chi[(z + j) % p]
    check(direct == shifted, p, x, y, direct, shifted)
    check(sum(omega.values()) == h * h * a_max, p, x, y)

    # Count by the primitive ordered pair (u,v) and a translated lattice.
    total = 0
    for u in range(1, a_max + 1):
        for v in range(1, a_max + 1):
            if gcd(u, v) != 1:
                continue
            count = Counter(i * v - j * u for i in range(1, h + 1)
                            for j in range(1, h + 1))
            check(max(count.values()) <= 1 + (h - 1) // max(u, v), u, v, h)
            total += (a_max // max(u, v)) * sum(
                count[m] * count[n] for m in count for n in count
                if (m - x * n - (u - v) * y) % p == 0
            )
    check(total == sum(w * w for w in omega.values()), p, x, y, total)
    return total


def main():
    rows = strata = cases = collisions = 0
    for p in (5, 11, 17, 29, 43, 59):
        h = isqrt(p)
        chi = [0 if i == 0 else 1 if pow(i, (p - 1) // 2, p) == 1 else -1
               for i in range(p)]
        for x in range(p):
            rows += 1
            strata += check_endpoints(p, x, h, chi)
            for y in sorted({0, 1, p // 3, p - 1}):
                collisions += check_shifted(p, x, y, h, chi)
                cases += 1
    print(f"{rows} rows, {strata} signed endpoint strata, {cases} shifted cases, "
          f"{collisions} ordered collisions")


if __name__ == "__main__":
    main()
