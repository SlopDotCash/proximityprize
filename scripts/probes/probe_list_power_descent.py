#!/usr/bin/env python3
"""Exact controls for list-power-descent.md and list-pole-separation.md.

These checks verify the finite witnesses, negacyclic determinant estimates
on small blocks, and the uniform arithmetic in the written theorem. They
do not enumerate production words or assume that small cases transfer.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def locator(points, p):
    # Low to high.
    a = [1]
    for x in points:
        a = [(b - x * c) % p for b, c in zip([0] + a, a + [0])]
    return a


def evaluate(poly, x, p):
    value = 0
    for c in reversed(poly):
        value = (value * x + c) % p
    return value


def example():
    p, n, k = 97, 32, 16
    grid = {x for x in range(1, p) if pow(x, n, p) == 1}
    t = {1, 12, 18, 19, 22, 28, 30, 33, 34, 42, 45, 46, 47, 50, 55, 64, 67, 69, 70, 77, 79}
    a = 62
    assert len(grid) == n and t < grid and len(t) == k + 5
    assert not {a, p - a} & grid and a != p - a
    assert all(sum(pow(x, j, p) for x in t | {a}) % p == 0 for j in (1, 3, 5))
    w = locator(t | {a}, p)
    u = locator({(-x) % p for x in t | {a}}, p)
    msg = [(c - d) % p for c, d in zip(w, u)]
    assert len(w) == k + 7 and w[-1] == 1 and any(msg) and not any(msg[k:])
    assert {x for x in grid if evaluate(w, x, p) == 0} == t
    assert {x for x in grid if evaluate(w, x, p) == evaluate(msg, x, p)} == {
        (-x) % p for x in t
    }
    print("F_97 counterexample verified at n=32, k=16, t=21, R=6")


def norm(a):
    """Norm of A mod Z^m+1 by descent from Z to Z^2."""
    m = len(a)
    if m == 1:
        return a[0]
    b = [0] * (m // 2)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            if (i + j) % 2 == 0:
                b[(i + j) % m // 2] += x * y * (-1) ** (j + (i + j) // m)
    return norm(b)


def block_checks():
    trials = 0
    for p, m, root in [(17, 4, 2), (97, 8, 8), (193, 16, 8)]:
        assert pow(root, m, p) == p - 1
        for h in range(1, 4):
            for modes in combinations(range(1, 2 * m, 2), h):
                for coeff in product((1, -2), repeat=h):
                    for twist in (0, 1):
                        a = []
                        for i in range(m):
                            d = sum(c * pow(root, j * i, p) for j, c in zip(modes, coeff))
                            if twist:
                                a.append((2 * d % (2 * p)) - p)
                            else:
                                a.append((d + p // 2) % p - p // 2)
                        actual = {j for j in range(1, 2 * m, 2)
                                  if evaluate(a, pow(root, -j, p), p)}
                        assert actual == set(modes)
                        det = abs(norm(a))
                        factor = p ** (m - h) * 2 ** (twist * (m - 1))
                        assert det > 0 and det % factor == 0
                        assert det**2 <= sum(x * x for x in a) ** m
                        trials += 1
    print(f"{trials} ordinary and odd-lift norm checks passed")


def sponsor():
    n, m = 2**30, 2**13
    for a in range(33):
        for b in range(33 - a):
            if a + b == 32 and a % 2:
                continue
            for v in range(6):
                active = [j // 2**v for j in range(-a, b + 1) if (j >> v) & 1 and j % 2**v == 0]
                assert len(active) <= 16 and len(set(j % (2 * m) for j in active)) == len(active)
                assert n % (2**v * 2 * m) == 0
    assert 2 * 16 * 256 == m
    energy = Fraction(n, 8 * m)
    rate = Fraction(1, 16)
    exponent = 8 * rate * (1 - rate) * energy
    assert energy == 16384 and exponent == 7680
    # e^3 > 16 already from the terms through degree four of exp(3).
    assert sum(Fraction(3**i, prod(range(1, i + 1))) for i in range(5)) > 16
    assert n + 1 < 2**31 and 31 + 32 * 256 - 4 * (exponent // 3) == -2017
    assert 1 + (m // 2) * Fraction(1, 1023) > 2
    twisted = exponent * Fraction(1023, 1024)
    assert twisted >= 7672 and 31 + 30 + 31 * 256 - 4 * (twisted // 3) == -2231
    for d in (2, 4, 8, 16):
        for r in range(1, 33):
            for s in range(r + 1):
                t = n // d + r - s
                assert n // 16 <= t <= 15 * n // 16
                assert n // 16 - 256 * r - 1 > 128
    print("Production arithmetic verified. Untwisted savings 2017 bits, twisted 2231 bits.")


def pole_checks():
    """Test the split witness and the exceptional product on complete small grids."""
    p = 97
    for n in (8, 16):
        k, r = n // 2, 2
        t = k + r
        grid = {x for x in range(1, p) if pow(x, n, p) == 1}
        assert len(grid) == n
        b = next(x for x in range(1, p) if x not in grid)
        classes = {}
        zero_sum = Counter()
        for points in combinations(sorted(grid), t):
            u = prod(points) % p
            v = prod(b - x for x in points) % p
            assert u in grid and v
            classes.setdefault((u, v), []).append(points)
            if sum(points) % p == 0:
                zero_sum[u] += 1
        squares = {x * x % p for x in grid}
        assert all(zero_sum[g] % 2 == int(g in squares) for g in grid)
        largest = max(classes.values(), key=len)
        assert len(largest) * n * (p - 1) >= comb(n, t)
        a = locator(largest[0], p)
        received = {x: evaluate(a, x, p) * pow(x * (x - b), -1, p) % p for x in grid}
        messages = set()
        for points in largest:
            residual = [(c - d) % p for c, d in zip(a, locator(points, p))]
            message = [0] * k
            assert not residual[t]
            for i in reversed(range(k)):
                message[i] = residual[i + 2]
                residual[i + 2] = 0
                residual[i + 1] = (residual[i + 1] + b * message[i]) % p
            assert not any(residual)
            assert {x for x in grid if evaluate(message, x, p) == received[x]} == set(points)
            messages.add(tuple(message))
        assert len(messages) == len(largest)
        # Check all product labels, including the graph y = 1/(v*x).
        for v in grid - {1, p - 1}:
            sites = grid - {1, pow(v, -1, p)}
            h = {x: (1 - v * x) * pow(1 - x, -1, p) % p for x in sites}
            assert len(set(h.values())) == len(sites) and all(h.values())
            counts = Counter()
            for x, y in product(sites, repeat=2):
                z = h[x] * h[y] % p
                assert ((z - v) * x + 1 - z - y * ((z - v * v) * x - (z - v))) % p == 0
                assert (z == v) == (x * y * v % p == 1)
                counts[z] += 1
            assert counts[v] == len(sites)
        print(f"F_97, n={n}: split witness of {len(messages)} messages, parity and product graphs passed")


def pole_arithmetic():
    """Rational upper bounds for the written comparisons, including the analytic tails."""
    n = 2**30
    a = Fraction(585, 10000)
    assert sum(Fraction(7, 10)**j / factorial(j) for j in range(5)) > 2
    assert 6 * a * 16350 > Fraction(7, 10) * 8198
    assert 2 * a * 512 > Fraction(7, 10) * 85
    assert 8198 > 30 + 31 * 256 and 31 - 85 == -54
    assert 4 * 4000 < 16350 and 3 * 4 * 512 + 1 < 16384
    assert Fraction(16384 * 1023, 1024) - Fraction(1, 2) > 16350
    assert 8 * Fraction(15, 256) * (16368 - Fraction(1, 2)) > 7671
    # pi^2 < 10. Four punctures covers the estimates with a second edit too.
    beta = 1 - Fraction(4 + 80 * 512, n)
    loss = Fraction(293, 100000)
    assert Fraction(3143680, n) / beta**4 + n * Fraction(1, 2**54) < loss
    u, size = 322, n // 32
    assert u**3 <= size and u*u - 1 + size * (u - 1) < 2**40
    assert u*u - 1 + size * (3 * u - 2) <= 3 * u * size
    bias = Fraction(99, 100)
    assert 1 - Fraction(20 * 32 * 512, size) > bias
    assert n * (Fraction(1, 2**53) + Fraction(3, u * size) / bias**4) < Fraction(1, 3)
    # The cost-separated sum per character pair is at most 3*n*exp(-468).
    assert 8 * a * 2045 >= 468 and 2 * a * 4000 >= 468
    assert Fraction(7, 10) * 668 < 468 and 32 - 668 < -630
    assert 30 + 256 - 630 < -340
    eps = Fraction(1, 2**2000)
    assert 1 + eps < Fraction(2**256, 2**256 - 1)
    for d in (2, 4, 8, 16):
        for r in range(1, 33):
            t = n // d + r
            for missing in (0, 1, 2):
                for hit in range(missing + 1):
                    rate = Fraction(t - hit, n - missing)
                    assert rate * (1 - rate) >= a
                    if not hit:
                        assert rate * (1 - rate) >= Fraction(15, 256)
            assert (1 + eps) * (n - t) + loss * t < (1 - eps) * n
            assert (1 + eps) * (n - t) * (n - t - 1) + 2 * loss * t * (n - t) + (
                Fraction(201, 100)
            ) * t * (t - 1) < (1 - eps) * n * (n - 1)
    print("Pole separation and antipodal-edit constants verified at all four rates and 32 depths")


def two_edit_checks():
    """Check the eight evaluations and the full-pair products directly in F_193."""
    p, n = 193, 64
    grid = {x for x in range(1, p) if pow(x, n, p) == 1}
    assert len(grid) == n
    checked = 0
    for a in grid - {1}:
        sites = grid - {1, a}
        if pow(a, 2, p) == p - 1:
            # X + a/X is in the eight-factor kernel at order four.
            assert (a**3 - 1 + (1 - a) * a) % p == 0
            assert ((1 - a**3) * a + a**3 - a**2) % p == 0
        for j in range(1, 32):
            z = pow(a, j, p)
            det = (z**3 - 1) * (1 - z**3) - (1 - z) * (z**3 - z**2)
            assert (det % p == 0) == (pow(z, 4, p) == 1)
        pair_values = {}
        for x in sites:
            other = a * pow(x, -1, p) % p
            assert other in sites
            g = (1 - x) * (1 - other) % p
            assert g and (a - x) * (a - other) % p == a * g % p
            pair = frozenset((x, other))
            assert pair_values.setdefault(g, pair) == pair
        ratios = set()
        for x in grid:
            y = x * x % p
            pos = (x, -x % p, a * a * pow(y, -1, p) % p, y * pow(a, -3, p) % p)
            neg = (x * pow(a, -1, p) % p, -x * pow(a, -1, p) % p, y,
                   a**3 * pow(y, -1, p) % p)
            if not set(pos + neg) <= sites:
                continue
            ratios.add(tuple(prod(b - u for u in pos) * pow(prod(b - u for u in neg), -1, p) % p
                             for b in (0, 1, a)))
            for i in range(-8, 9):
                lhs = sum(pow(u, i, p) for u in pos) - sum(pow(u, i, p) for u in neg)
                rhs = -(1 - pow(a, -3 * i, p)) * pow(y, i, p)
                rhs -= (pow(a, 2 * i, p) - pow(a, i, p)) * pow(a * pow(y, -1, p), i, p)
                if i % 2 == 0:
                    rhs += 2 * (1 - pow(a, -i, p)) * pow(y, i // 2, p)
                assert (lhs - rhs) % p == 0
                checked += 1
        assert len(ratios) == 1
    print(f"{checked} monomial checks of the eight-factor cancellation and all pair labels passed")


def two_edit_arithmetic():
    n = 2**30
    for s, a, cost, m, rates in [
        (8, Fraction(585, 10000), 9000, 4096, (2, 4, 8, 16)),
        (15, Fraction(109, 1000), 4300, 8192, (2, 4, 8)),
        (31, Fraction(18, 100), 2600, 16384, (2, 4)),
    ]:
        assert a * cost >= 468 and m >= 512 * 2 * ((s + 1) // 2)
        assert (96 * cost + 96) * m < 4 * n
        d = 2
        while d <= s:
            small = 512 * ((s // d + 1) // 2)
            assert small & (small - 1) == 0
            assert (12 * d * cost + 8) * d * small < 4 * n
            d *= 2
        for divisor in rates:
            for j in range(s + 1):
                t = n // divisor + j + 1
                rate = Fraction(t - 2, n - 2)
                assert rate * (1 - rate) >= a
    assert 234 > Fraction(7, 10) * 334
    assert 2**30 * (Fraction(1, 2**334) + Fraction(2, 2**668)) < Fraction(1, 2**303)
    a, bias = Fraction(585, 10000), Fraction(999, 1000)
    pairs = (n - 4) // 2
    assert a**2 * pairs / 1000 > 100 and a * (Fraction(n, 1000) - 2) > 100
    assert Fraction(n, pairs) / bias**2 + Fraction(n**2, 2**100) < Fraction(2005, 1000)
    assert Fraction(3143680, n) / bias**4 + Fraction(n**2, 2**100) < Fraction(3, 1000)
    assert Fraction(2008, 1000) + Fraction(2**286, 2**303) < Fraction(201, 100)
    print("Chord thresholds and reciprocal-pair probability bounds verified")


if __name__ == "__main__":
    example()
    block_checks()
    sponsor()
    pole_checks()
    pole_arithmetic()
    two_edit_checks()
    two_edit_arithmetic()
