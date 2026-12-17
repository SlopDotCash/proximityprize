#!/usr/bin/env python3
"""Check the integer and finite orbit counts in apolar-orbit-weights.md.

The finite words and weighted correspondences are controls, not models
of all apolar constraints. No point search on the production grid is used.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def node():
    # x=t^2+1, y=1+t(t^2-1). Away from x=2, t=(y-1)/(x-2).
    p = 17
    points = []
    for parameter in (1, -1):
        x = (parameter**2 + 1) % p
        y = (1 + parameter * (parameter**2 - 1)) % p
        dx, dy = 2 * parameter % p, (3 * parameter**2 - 1) % p
        require(dx and dy and pow(x, 8, p) == pow(y, 8, p) == 1, "node is on the grid")
        points.append((x, y, dy * pow(dx, -1, p) % p))
    require(
        len(set(points)) == 2 and len({point[:2] for point in points}) == 1,
        "lost branches",
    )
    print("Node control: two different slopes over one pair", points)


def rotation(word, h, offset):
    offset %= h
    return ((word >> offset) | (word << (h - offset))) & ((1 << h) - 1)


def gap(word, r):
    return (-word.bit_count()) % r


def branch(a, b, r):
    i = (a & ~b).bit_count()
    j = (b & ~a).bit_count()
    x = gap(a, r)
    y = gap(b, r)
    require(a.bit_count() + j == b.bit_count() + i, "branch balance")
    exact = y if i + j == 0 else 0
    require(x <= j + x * i + y * j + exact, "first branch price")
    require(y <= i + x * i + y * j + exact, "reverse branch price")
    return i, j, exact


def binary_controls():
    total = 0
    for h in (2, 4, 8):
        for r in (2, 4, 8, 16, 32):
            for a in range(1 << h):
                orbit = Counter(rotation(a, h, i) for i in range(h))
                repeats = orbit[a]
                require(
                    h % repeats == a.bit_count() % repeats == 0,
                    "stabilizer divisibility",
                )
                if gap(a, r):
                    require(2 * repeats <= r, "small stabilizer")
                for b in range(1 << h):
                    branch(a, b, r)
                    if gap(b, r):
                        require(2 * orbit[b] <= r, "number of exact phases")
                    total += 1
    print("Binary branch controls:", total, "ordered comparisons, both orientations")


def graph_control(n, h, c, d, active, weights, r):
    # Exponents modulo n. The second projection has order exactly h.
    require(n // gcd(n, d) == h and (h * c) % n == 0, "action orders")
    X = [sum(1 << j for j in range(h) if (x + j * c) % n in active) for x in range(n)]
    Y = [sum(1 << j for j in range(h) if (y + j * d) % n in active) for y in range(n)]
    b = sum(weights[0])
    for row in weights:
        require(sum(row) == b, "first degree")
    for col in zip(*weights):
        require(sum(col) == b, "second degree")
    misses_x = sum(weights[x][y] for x in active for y in range(n) if y not in active)
    misses_y = sum(weights[x][y] for y in active for x in range(n) if x not in active)
    totals = [0, 0, 0, 0, 0]
    collision_cost = sum(v * (v - 1) for row in weights for v in row)
    for x, y in product(range(n), repeat=2):
        mult = weights[x][y]
        require(mult == weights[(x + c) % n][(y + d) % n], "branch count is preserved")
        i, j, exact = branch(X[x], Y[y], r)
        for index, value in enumerate(
            (i, j, exact, gap(X[x], r) * i, gap(Y[y], r) * j)
        ):
            totals[index] += mult * value
    i, j, exact, wi, wj = totals
    require((i, j) == (h * misses_x, h * misses_y), "mismatch sum")
    gx = sum(gap(word, r) for word in X)
    gy = sum(gap(word, r) for word in Y)
    require(
        gx * b <= j + wi + wj + exact and gy * b <= i + wi + wj + exact,
        "two weighted counts",
    )
    require(gy % h == 0 and (gy // h + len(active)) % r == 0, "orbit sum")
    for y in range(n):
        if gap(Y[y], r) == 0:
            continue
        matches = [x for x in range(n) if X[x] == Y[y]]
        mass = sum(weights[x][y] for x in matches)
        sq = sum(weights[x][y] ** 2 for x in range(n))
        require(2 * h * len(matches) <= r * n, "equal words")
        require(h * (sq - b) <= collision_cost, "branch duplication over an orbit")
        require(mass**2 <= len(matches) * sq, "row Cauchy")
        require(
            2 * h * h * mass**2 <= n * r * (collision_cost + h * b), "combined estimate"
        )


def graph_controls():
    rng = Random(16777216)
    count = 0
    for n in (8, 16, 32):
        for h in (4, 8):
            d = n // h
            for multiplier in range(h):
                c = d * multiplier
                for r in (4, 8, 16, 32):
                    active = {i for i in range(n) if rng.randrange(4) != 0}
                    # Average several permutation graphs under the paired action.
                    weights = [[0] * n for _ in range(n)]
                    for multiplicity in (1, 2, 5):
                        perm = list(range(n))
                        rng.shuffle(perm)
                        for x, y in enumerate(perm):
                            for k in range(h):
                                weights[(x + k * c) % n][(y + k * d) % n] += (
                                    multiplicity
                                )
                    graph_control(n, h, c, d, active, weights, r)
                    count += 1
    print(
        "Weighted cyclic correspondences:", count, "including unequal rotation orders"
    )


def production():
    n = 2**30
    ell = (n // 4 - 1) // 3
    min_component = 7456542
    require(2 * n * ell * (3 * ell - 1) == 51580834393763427249029120, "characteristic")
    for t in range(7):
        N = 3 * n // 4 + 6 + t
        M = n // 4 + (2 if t == 0 else 1)
        m = 0 if t == 0 else t + 3
        delta = 9 * M - 2 * n
        b = (delta + 5) // 6
        require(6 * (b - 1) < delta <= 6 * b, "coordinate-image cutoff")
        require(N == 3 * M + m, "total missed-coordinate budget")
        kernel = 4 if t == 0 else 16 if t <= 3 else 32
        require(100 * m < 99 * ((-N) % kernel), "pure rotation")
        require(100 * (1 + kernel) <= min_component, "kernel row loss")
        if t == 0:
            h = 65536
            require(b == 44739246 and N % 4 == 2, "saturation")
            # Cauchy gives h^2 b^2 <= 2n(2(b-1)^2-2g+hb).
            # The quadratic terms cancel. The remaining coefficient is negative.
            require(
                h * h == 4 * n and delta - 12 > 3 * (h - 4), "saturated genus saving"
            )
        else:
            h, p, u = (262144, 710, 36) if t <= 2 else (524288, 355, 71)
            require(b == 44739245, "spare coordinate-image cutoff")
            # For b' >= b, the term h/b' can only decrease.
            rhs = Fraction(16 * n, h * h) * (2 + Fraction(h, b))
            require(rhs < Fraction(p, 1000) ** 2, "weighted exact matches")
            require(
                1000 * h <= u * min_component and min_component >= 1000,
                "pointwise losses",
            )
            require(
                (999 - 2 * u - p) * ((-N) % 32) > 1000 * m, "strict two-way comparison"
            )
        cap = (h // 2) * (kernel // 2)
        floor = n * b // cap
        target = [
            733007806464,
            45812986880,
            45812986880,
            22906493440,
            11453246720,
            11453246720,
            11453246720,
        ][t]
        require(n % cap == 0 and floor == target, "power image")
        print(
            f"t={t} projection<={h // 2} kernel<={kernel // 2} symmetry<={cap} height>={floor}"
        )


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    node()
    binary_controls()
    graph_controls()
    production()
    print("PASS: collision-image restrictions only. No predecessor exclusion.")


if __name__ == "__main__":
    main()
