#!/usr/bin/env python3
"""Exact paired Frobenius derivative test on a symmetric quarter-rate union.

See docs/research/proximity-gap/quarter-split-involution-levels.md for the
character trace, p-adic precision, and integer matrix multiplication proofs.
Requires NumPy. Products use only exact integer arithmetic.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import comb

import numpy as np

P = 257
M = 7
D = 2 * M
N = 64
ROOT = pow(3, (P - 1) // N, P)
PRECISION = 3 * M // 2 + 1
MOD = P**PRECISION


def locator(roots):
    """Return the monic polynomial with these roots, in increasing degree."""
    coeff = [1]
    for x in roots:
        coeff = [(u - x * v) % P for u, v in zip([0] + coeff, coeff + [0])]
    return coeff


def vp_factorial(n):
    value = 0
    while n >= P:
        n //= P
        value += n
    return value


def power_poly(f, e):
    """Power coefficients via logarithmic differentiation and guarded division."""
    # A scalar in F_p^* contributes 1 to the cubic symbol. Normalize at zero.
    unit = pow(f[0], -1, P)
    g = [(a * unit) % P for a in f]
    degree = (len(g) - 1) * e
    modulus = MOD * P**vp_factorial(degree)
    values = [1]
    terms = [(k, (e + 1) * k, a) for k, a in enumerate(g) if k and a]
    for n in range(1, degree + 1):
        v = sum((j - n) * a * values[n - k] for k, j, a in terms if k <= n)
        v %= modulus
        d = n
        while d % P == 0:
            assert v % P == 0
            d //= P
            v //= P
            modulus //= P
        values.append((v + (-v * pow(modulus, -1, d) % d) * modulus) // d)
    assert modulus == MOD
    return np.array([v % MOD for v in values] + [0], dtype=object)


def matrix(poly, twist, left, right):
    i = np.arange(twist, left + 1)[:, None]
    j = np.arange(twist, right + 1)[None, :]
    k = P * j - i - twist * ((P - 1) // 2)
    return poly[np.where((k >= 0) & (k < len(poly) - 1), k, -1)]


def digits(a, bits):
    return [np.array((a >> n) & ((1 << bits) - 1), dtype=np.int64)
            for n in range(0, MOD.bit_length(), bits)]


def multiply(a, b):
    """Dot products of small nonnegative digits, recombined in Python integers."""
    bits = 26
    u, v = digits(a, bits), digits(b, bits)
    # Accumulate one diagonal of the convolution at a time in signed int64.
    assert len(u) * a.shape[1] * ((1 << bits) - 1)**2 < 1 << 63
    out = 0
    for k in range(len(u) + len(v) - 2, -1, -1):
        terms = (np.einsum("ik,kj->ij", u[i], v[k-i])
                 for i in range(len(u)) if 0 <= k - i < len(v))
        out = (out << bits) + sum(terms).astype(object)
    return out % MOD


def weights():
    """Coefficients of sum binom(-1/3,i) (Z-1)^i through i=precision-1."""
    w = [0] * PRECISION
    b = Fraction(1)
    for i in range(PRECISION):
        c = b.numerator * pow(b.denominator, -1, MOD) % MOD
        for j in range(i + 1):
            w[j] += c * comb(i, j) * (-1)**(i - j)
        b *= Fraction(-1 - 3 * i, 3 * (i + 1))
    return [x % MOD for x in w]


def signed(x):
    x %= MOD
    return x if 2*x < MOD else x - MOD


def rootsums(f):
    dims = [3 * M - 2, 3 * M]
    assert all(2 * g * P**(g // 2) < MOD for g in dims)
    sums = [[0] * (g // 2) for g in dims]
    for k, w in enumerate(weights()):
        length = 3 * k + 1
        a = power_poly(f, length * ((2 * P - 1) // 3))
        b = power_poly(f, length * ((P - 2) // 3))
        for twist, row in enumerate(sums):
            x, y = M * length, 2 * M * length
            mat = multiply(matrix(a, twist, x, y), matrix(b, twist, y, x))
            z = mat
            for j in range(len(row)):
                if j:
                    z = multiply(z, mat)
                row[j] -= (P**(2*j + 2) - 1) * w * int(np.trace(z))

    return [[signed(s - 2 * (1 - t)) for s in row] for t, row in enumerate(sums)]


def characteristic(power_sums):
    coeff = [1]
    g = 2 * len(power_sums) + 1
    for i, s in enumerate(power_sums, 1):
        assert abs(s) <= g * P**i
        z = -sum(c * power_sums[i-j-1] for j, c in enumerate(coeff))
        assert z % i == 0
        coeff.append(z // i)
    ans = coeff + [coeff[i] * P**(g - 2*i) for i in range(len(coeff) - 1, -1, -1)]
    assert sum(a * (-P)**(g - i) for i, a in enumerate(ans)) == 0
    return ans


def level(coeff):
    g = len(coeff) - 1
    return sum((g-i) * a * (-P)**(g-i-1) for i, a in enumerate(coeff[:-1]))


def direct_counts(f):
    """Independent point counts over F_(257^2), using w^2 = 3."""
    assert pow(3, (P - 1) // 2, P) == P - 1
    x = np.arange(P**2, dtype=np.int64)

    def mul(u, v):
        a, b = u
        c, d = v
        return (a*c + 3*b*d) % P, (a*d + b*c) % P

    def count(point):
        # Evaluate f by Horner, then detect nonzero cubes by exponentiation.
        a, b = 0, 0
        for c in reversed(f):
            a, b = mul((a, b), point)
            a = (a + c) % P
        zeros = np.count_nonzero((a == 0) & (b == 0))
        v = (a, b)
        u = (1, 0)
        e = (P**2 - 1) // 3
        while e:
            if e % 2:
                u = mul(u, v)
            v = mul(v, v)
            e //= 2
        cubes = np.count_nonzero((u[0] == 1) & (u[1] == 0))
        return 3 + int(zeros) + 3 * int(cubes)

    points = (x % P, x // P)
    return count(points), count(mul(points, points))


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    exponents = (0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 23, 26, 27, 29)
    assert N == 4 * (D + 2) and pow(ROOT, N // 2, P) == P - 1
    assert P > 3 * D and P % 3 == 2 and M % 2 == 1
    sites = {pow(ROOT, 2*i, P) for i in exponents}
    assert len(sites) == 3 * M
    f = locator(sites)
    c0, c = direct_counts(f)
    print("Direct F_(257^2) counts for C0 and C:", c0, c, flush=True)
    sums = rootsums(f)
    assert c0 == P**2 + 1 - 2 * sums[0][0]
    assert c == c0 - 2 * sums[1][0]
    plus, minus = [level(characteristic(s)) for s in sums]
    assert plus == 132407927291692588642611615038518913672119395
    assert minus == 5232477932821683663474431931137744411902145474772
    print("G+'(-p), G-'(-p):", plus, minus)
    print("Residues modulo m:", plus % M, minus % M)
    pairs = [(d, 2*D-d) for d in range(M, 3*M+1)
             if plus % d == 0 and minus % (2*D-d) == 0]
    print("Mixed pairs:", pairs)
    assert plus % M and minus % M and not pairs
    print("The square test passes, but every labelling is excluded.")


if __name__ == "__main__":
    main()
