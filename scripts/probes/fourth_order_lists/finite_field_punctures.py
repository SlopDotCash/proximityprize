"""Exact checks for finite-field-punctures.md, with no field-size enumeration."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod

N = 1 << 30


def floors(d, b):
    q, r = divmod(d, b)
    return b * q * (q - 1) // 2 + r * q


def constraints(a, b, c, d):
    assert a > 0 and min(b, c) >= 2 and d > 0
    return d * (a + d - 1) - 2 * (floors(d, b) + floors(d, c))


def graph():
    a, b, c, d = 1049601, 2044, 1023, 1047380
    assert a * c == N - 1 and N * (c - 1) + a - 1 <= 2**40 and d <= 2**40
    assert 2 * (b + c) <= b * c
    rank = constraints(a, b, c, d)
    degree = a - 1 + N * (b + c - 2)
    sites = degree // d
    assert a * b * c - rank == 315852 and d * (a + d - 1) - a * b * c == 1606626188
    assert sites == 3142144
    print(
        "Taylor rank, dimension, degree, matched sites", rank, a * b * c, degree, sites
    )
    return sites // 2


def averages(T):
    for d, t, j, cap, limit in (
        (2, 398320, 7403, 398373, 553),
        (4, 101307, 3323, 101337, 1126),
        (8, 26153, 1630, 26169, 2325),
        (16, 6953, 819, 6961, 4947),
    ):
        k = N // d
        m = k + 3
        assert 2 <= j <= min(T, t + 1) and 2 * j <= m
        x = max(t + 1, j * t // (j - 1))
        tail = F(
            3 * comb(N, 4) * comb(T, j) * comb(m, 2 * j) * (x - t),
            comb(T, 2) * comb(N, 2 * j) * comb(x, j),
        )
        assert ceil(t + tail) == cap
        e = N - k - 1
        pairs = comb(e - 1, 2) - (e - 1) // 2
        ratio = F(N * e * (e - 1) * cap, (k + 2) * (k + 3) * pairs * (k + 1))
        assert ratio * 10**14 < limit
        # The unrounded expression still exceeds any 256-bit sponsor budget.
        assert min(k + 1, e) >= 256 and ratio * 2**256 > N * 2**128
        print(
            "rate denominator, mean ceiling, ratio times 10^12", d, cap, ratio * 10**12
        )


def nonlifting():
    for s, size, bound in ((11, N, 75366), (12, N // 4, 481000), (13, N // 8, 268000)):
        block = size // (s + 1)
        candidates = comb(block, s)
        motions = 3 ** (s * (s - 1))
        assert (s - 1) ** (s - 1) < (2**254) ** 2
        failure = (s + 1) * (F(4 * 2**256, candidates) + F(2 * motions, 2**254))
        assert failure < F(bound, 10**6) < 1
        if s == 11:
            assert candidates // 2**256 == 636 and motions > N
        for d in (2, 4, 8, 16):
            k = N // d
            assert s * (s + 1) <= k + s + 1 <= N - (s + 1)
        print(
            "block size, minimum whole mean, failure below millionths",
            block,
            candidates // 2**256,
            bound,
        )


def smaller_primes():
    k = N // 2
    cap = (6 * 12**2) ** 2
    for p, witness in ((270 * N + 1, 7), (3 * N + 1, 5)):
        assert (p - 1) % N == 0 and pow(witness, (p - 1) // 2, p) == p - 1 and N * N > p
    p = 270 * N + 1
    pairs = ceil(F((k + 3) * (k + 1), p - 1))
    assert p > 256 * N and pairs == 994206 > cap == 746496
    p = 3 * N + 1
    rows = (k + 2 - 9) * (N // 4) * (N // 4 - 10)
    ratio = F(rows * (p - N + k + 2) * (k + 3), p**3 * cap * (N - k - 2))
    assert ratio > F(416196, 100000)
    assert min(k + 3, N - k - 3) >= 256 and cap * 2**256 > rows
    print("ordered pairs, lower ratio for average list", pairs, ratio)


def locator(roots):
    coefficients = [1]
    for x in roots:
        coefficients = [
            a - x * b
            for a, b in zip([0] + coefficients, coefficients + [0], strict=True)
        ]
    return coefficients


def determinant(rows):
    return sum(
        (-1) ** sum(i > j for i, j in combinations(pi, 2))
        * prod(row[i] for row, i in zip(rows, pi, strict=True))
        for pi in permutations(range(len(rows)))
    )


def polarization():
    s = 3
    groups = [tuple(range(i * s + 1, i * s + 1 + s)) for i in range(s + 1)]
    edges = list(combinations(range(s + 1), 2))
    total = 0
    for perm in product(*(permutations(g) for g in groups)):
        value = prod(perm[j][i] - perm[i][j - 1] for i, j in edges)
        assert value > 0
        total += value
    diag = determinant([locator([i] * s) for i in range(s + 1)])
    vand = prod(j - i for i, j in edges)
    assert abs(diag) == vand * prod(comb(s, i) for i in range(s + 1))
    assert (
        determinant(list(map(locator, groups))) * vand * factorial(s) ** (s + 1)
        == total * diag
    )
    print("polarized degree, sum of products", s, total)


def choose(m, r):
    return comb(m, r) if m >= 0 else (-1) ** r * comb(-m + r - 1, r)


def jet_control():
    """Eliminate evaluated Taylor tests for g=(X-1)/(X-2) over F_257."""
    p, n, a, b, c, d = 257, 32, 8, 7, 4, 12
    assert a * c <= n and n * (c - 1) + a - 1 < p and d <= p and 3 + a + 2 * d <= p
    pivots = {}
    exps = list(product(range(a), range(c), range(b)))
    ranks = []
    for i in range(d):
        old = len(pivots)
        for x in range(3, 3 + a + 2 * i):
            g = [
                [
                    sum(
                        choose(n * v, r)
                        * pow(x - 1, -r, p)
                        * choose(-n * v, h - r)
                        * pow(x - 2, r - h, p)
                        for r in range(h + 1)
                    )
                    % p
                    for h in range(i + 1)
                ]
                for v in range(b)
            ]
            row = [
                sum(
                    choose(l + n * u, r) * pow(x, l - r, p) * g[v][i - r]
                    for r in range(i + 1)
                )
                % p
                for l, u, v in exps
            ]
            for j in sorted(pivots):
                if row[j]:
                    row = [
                        (y - row[j] * z) % p
                        for y, z in zip(row, pivots[j], strict=True)
                    ]
            if any(row):
                j = next(index for index, y in enumerate(row) if y)
                pivots[j] = [y * pow(row[j], -1, p) % p for y in row]
        step = len(pivots) - old
        assert step == a + 2 * i - 2 * (i // b + i // c)
        ranks.append(step)
    assert sum(ranks) == constraints(a, b, c, d) == 194 < a * b * c < d * (a + d - 1)
    print("small exact ranks", ranks, sum(ranks))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    averages(graph())
    jet_control()
    nonlifting()
    polarization()
    smaller_primes()
