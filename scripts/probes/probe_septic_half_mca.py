#!/usr/bin/env python3
"""Verify the six-septic half-rate MCA witness and its rank-one drop."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb, prod


P = 730750818665451459101842416358141509841924915201
N = 1 << 30
W = 354883377278589916966801398793136795122591134066
ERRORS = (791, 24692, 25378, 33730, 34972, 57505)
SPECIAL = (2, 4)


def rows(a):
    """Rows of quotient coefficients in descending degrees 15 through 8."""
    u = (-1 - a + a**2 - a**3, 0, 2*a - 2*a**2, 2 - 2*a + 2*a**2,
         -1 + a - a**2 - a**3, 2, 0, 0)
    v = (-1 - a**3, 0, a**3 - a**2, -a + a**2 - a**3, 0, 0, 0, 1)
    return u, v, 1 + a - a**2 + a**3


# Integer arithmetic in Z[z] / (z^8 + 1), using ascending coefficients.
class Ring(tuple):
    def __new__(cls, value=0):
        if isinstance(value, int):
            value = (value,) + (0,) * 7
        result = tuple.__new__(cls, value)
        assert len(result) == 8
        return result

    def __add__(self, rhs):
        return Ring(x + y for x, y in zip(self, Ring(rhs)))

    __radd__ = __add__

    def __neg__(self):
        return Ring(-x for x in self)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return (-self) + lhs

    def __mul__(self, rhs):
        coeff = [0] * 8
        other = Ring(rhs)
        for i, x in enumerate(self):
            for j, y in enumerate(other):
                coeff[(i + j) % 8] += x * y * (1 if i + j < 8 else -1)
        return Ring(coeff)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        value = Ring(1)
        for _ in range(n):
            value *= self
        return value

    def norm(self):
        value = Ring(1)
        for j in range(1, 16, 2):
            out = [0] * 8
            for i, x in enumerate(self):
                out[(i * j) % 8] += x * (-1)**(i * j // 8)
            value *= Ring(out)
        assert not any(value[1:])
        return value[0]


def locator(mask, sites):
    coeff = [Ring(1)]
    for j, x in enumerate(sites):
        if mask >> j & 1:
            coeff = [a - x*b for a, b in zip([0] + coeff, coeff + [0])]
    return coeff


def dot(f, row):
    return sum(x*y for x, y in zip(f, row))


def symbol_check():
    """Both shifted locator equations and the projective separation tests."""
    z = Ring((0, 1, 0, 0, 0, 0, 0, 0))
    sites = [z**j for j in range(16)]
    u, v, rho = rows(z**2)
    events = {}
    for i, mask in enumerate(ERRORS):
        assert mask.bit_count() == 6
        f = locator(mask, sites)
        assert len(f) == 7
        for row in (u, v):
            for shift in (0, 1):
                assert dot(f, row[shift:]) == Ring(0)
        for j in range(16):
            if mask >> j & 1:
                f = locator(mask ^ (1 << j), sites)
                assert len(f) == 6
                events[j, i] = dot(f, u), dot(f, v)
    assert len(events) == 36
    assert events[SPECIAL][0] == rho * events[SPECIAL][1]
    histogram = Counter()
    for key, other in combinations(events, 2):
        if key[0] == other[0] or SPECIAL in (key, other):
            a, b = events[key]
            c, d = events[other]
            h = (a*d - b*c).norm()
            assert h > 0 and h & (h - 1) == 0
            histogram[h.bit_length() - 1] += 1
    assert sum(histogram.values()) == 65
    print("24 shifted equations, 36 events, 65 determinant norms")
    print("Power of two exponents and counts", sorted(histogram.items()))


def evaluate(coeff, x, p):
    value = 0
    for c in reversed(coeff):
        value = (x * value + c) % p
    return value


def interpolate(x, y, p):
    coeff = [0] * len(x)
    for i, z in enumerate(x):
        b = [1]
        den = 1
        for j, t in enumerate(x):
            if i != j:
                b = [(a - t * d) % p for a, d in zip([0] + b, b + [0])]
                den = den * (z - t) % p
        factor = y[i] * pow(den, -1, p) % p
        coeff = [(a + factor * d) % p for a, d in zip(coeff, b)]
    return coeff


def direct(p, w):
    """Independent check by interpolation and 192 quotient evaluations."""
    assert pow(w, 8, p) == p - 1
    sites = [pow(w, j, p) for j in range(16)]
    assert len(set(sites)) == 16
    u, v, rho = rows(pow(w, 2, p))
    result = {}
    coeffs = []
    for row in (u, v):
        centre = [0] * 8 + list(reversed(row))
        y = [evaluate(centre, x, p) for x in sites]
        words = []
        for i, mask in enumerate(ERRORS):
            good = [j for j in range(16) if not (mask >> j & 1)]
            assert len(good) == 10
            f = interpolate([sites[j] for j in good[:8]], [y[j] for j in good[:8]], p)
            assert len(f) == 8
            words.append(f)
            for j, x in enumerate(sites):
                delta = (y[j] - evaluate(f, x, p)) % p
                if j in good:
                    assert delta == 0
                else:
                    result.setdefault((j, i), []).append(delta)
        assert len(set(map(tuple, words))) == 6
        coeffs.append([centre] + words)
    assert len(result) == 36
    slopes = {}
    for (j, i), (a, b) in result.items():
        den = (a - rho * b) % p
        if (j, i) == SPECIAL:
            assert den == 0 and b != 0
        else:
            assert den
            slopes[j, i] = b * pow(den, -1, p) % p
    return rho % p, slopes, coeffs


def check_counts(n, p, slopes):
    assert n % 64 == 0
    s = n // 16
    roots = [0] * 16
    roots[2] = roots[7] = s // 4 - 1
    roots[8] = roots[13] = s // 4
    assert all(0 <= x < s for x in roots)
    assert sum(roots) == s - 2 and 7 * s + sum(roots) + 1 == n // 2 - 1
    core = [sum(roots[j] if (mask >> j) & 1 else s for j in range(16))
            + (i == 4) for i, mask in enumerate(ERRORS)]
    assert core == [21 * s // 2 - 1 + (i == 2) for i in range(6)]
    assert min(core) >= n // 2
    errors = n - (min(core) + 1)
    assert 32 * errors == 11 * n
    count = 0
    for j in range(16):
        active = [val for (h, _), val in slopes.items() if h == j]
        assert len(set(active)) == len(active)
        count += len(active) * (s - roots[j] - (j == 2))
    assert count == 33 * s + 6 - (s - roots[2]) - 2 == 129 * s // 4 + 3
    assert comb(count, 2) < p
    return roots, core, errors, count


def small():
    """Construct every site and check every scheduled bad scalar on a 64-site grid."""
    n, p = 64, 65537
    s = n // 16
    g = pow(3, (p - 1) // n, p)
    assert pow(g, n // 2, p) == p - 1
    rho, slopes, coeffs = direct(p, pow(g, s, p))
    roots, core, errors, count = check_counts(n, p, slopes)
    a = pow(g, 2, p)
    grid = [pow(g, j, p) for j in range(n)]
    zeros = {grid[j + 16*r] for j in range(16) for r in range(roots[j])}
    assert a not in zeros
    raw = []
    for i in range(7):
        word = []
        for x in grid:
            y = pow(x, s, p)
            u, v = [evaluate(row[i], y, p) for row in coeffs]
            h = prod(x - t for t in zeros) % p
            word.append((v*h % p, (u - rho*v)*h % p))
        raw.append(word)
    for lam in range(p):
        lifted = [[((x - a)*(v + lam*b) % p, b) for x, (v, b) in zip(grid, r)] for r in raw]
        centre, heads = lifted[0], lifted[1:]
        labels = {}
        for i, head in enumerate(heads):
            assert sum(c == h for c, h in zip(centre, head)) == core[i]
            for r in range(2):
                f = interpolate(grid[:n//2], [h[r] for h in head[:n//2]], p)
                assert all(evaluate(f, x, p) == h[r] for x, h in zip(grid, head))
            for j, (x, c, h) in enumerate(zip(grid, centre, head)):
                if x == a or x in zeros or (j % 16, i) not in slopes:
                    continue
                z = (h[0] - c[0]) * pow(c[1] - h[1], -1, p) % p
                assert z == -(x - a) * (lam + slopes[j % 16, i]) % p
                labels[z] = (i, j)
        if len(labels) == count:
            break
    assert len(labels) == count
    for z, (i, j) in labels.items():
        assert centre[j][1] != heads[i][j][1]
        hits = sum((c[0] - h[0] + z*(c[1] - h[1])) % p == 0 for c, h in zip(centre, heads[i]))
        assert hits > n - errors - 1 and core[i] >= n // 2
    print("64-site direct check", count, "distinct labels at", errors, "errors, parameter", lam)


def verify():
    symbol_check()
    small()
    assert P == N * ((1 << 129) + 13) + 1
    rho, slopes, _ = direct(P, W)
    roots, core, errors, count = check_counts(N, P, slopes)
    assert errors == 369098752 and count == 2164260867
    budget = P // 2**128
    assert budget == 2 * N and count > budget
    print("rho", rho, "common roots", sum(roots), "degree bound", 7 * N // 16 + sum(roots) + 1)
    print("core sizes", core)
    print("errors", errors, "labels", count, "budget", budget, "excess", count - budget)
    print("collision exclusions at most", comb(count, 2), "below field size")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O")
    verify()
