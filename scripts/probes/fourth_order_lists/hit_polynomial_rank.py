"""Reproduce hit-polynomial-rank.md with exact support and finite-field checks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import pairwise, product
from math import comb, prod

if __package__:
    from . import hermite_hilbert_obstruction as raw
else:
    import hermite_hilbert_obstruction as raw

N, D, A = raw.N, raw.D, 722000000
GAMMA = A - D + 4
PRIMARY = raw.SPECS["primary"]
CROSSINGS = (
    (PRIMARY, 707234576),
    ((240000, 206550, 323100, 39750, 1128600), 705773114),
    ((4800000, 4131000, 6462000, 795000, 22572000), 705770380),
)


def ceiling(numerator, denominator):
    assert numerator > 0 and denominator > 0
    return -(-numerator // denominator)


def crossing(spec, expected):
    """Rule out full dimension on the indicated quadratic."""
    m, W, v, c, C = spec
    assert 0 < 4 * c <= W < m and 3 * v <= C and v <= 6897440
    z, total, weight = raw.moments(W, v, c, C)
    local = raw.rank(m, W, v, c, ((3, 2, C),))[2]
    cost = D * total - weight + N * local
    layers = raw.sum_nullities(W, v, c, C)
    first = (cost - (D - 4) * layers) // (m * z) + 1
    assert D < first == expected < A <= N
    assert 0 < m * first * z - cost + (D - 4) * layers <= m * z
    print("support", spec, "cost", cost, "sum", layers, "first", first)
    return z, m * A * z - cost, layers


def proper_bounds(surplus, last):
    """All lists, including nonsolvers. The tested G omits the ordinate."""
    _, W, v, c, _ = PRIMARY
    coarse = [ceiling(surplus, 2 * v * GAMMA * (cap + 1)) for cap in (v, W, c)]
    assert coarse == [40856506, 73515122, 337218619]

    # J <= W/d. For d > W only J = 0 is possible.
    def worst(cap):
        return max(
            max(v, 2 * d * j) * (j + 1)
            for d in range(1, W + 2)
            for j in [min(cap, W // d)]
        )

    denominators = [worst(cap) for cap in (W, c)]
    assert denominators == [6796984, 1357920]
    sharp = [ceiling(surplus, GAMMA * t) for t in denominators]
    assert sharp == [132311264, 662275792]
    small = ceiling(surplus, GAMMA * max(v, 8 * c) * (c + 1))
    quadratic = ceiling(surplus, GAMMA * max(v, 4 * last) * (last + 1))
    assert (small, quadratic) == (674437237, 880271978)
    print(
        "coarse",
        coarse,
        "sharper",
        sharp,
        "small last-slot",
        small,
        "quadratic",
        quadratic,
    )


def exceptional_bounds(z, surplus):
    """Relative rank necessary for singular solvers or those without a variation."""
    _, _, v, c, _ = PRIMARY
    num = 2 * (surplus - 4 * v * z)
    bounds = [ceiling(num, GAMMA * t * (c + 1)) for t in (v, c)]
    assert bounds == [1348869011, 11157602264]
    print("exceptional rank, unrestricted and smooth", bounds)


def primary(z, surplus, layers):
    _, W, v, c, C = PRIMARY
    assert (z, surplus, layers) == (
        50822371600969,
        166489840945840043469739,
        3156320494289292,
    )
    last = min(v // 2, W // 6, c, C // 10)
    assert last == 307
    proper_bounds(surplus, last)
    exceptional_bounds(z, surplus)
    levels = [
        raw.moments(W - 6 * i, v - 2 * i, c - i, C - 10 * i)[0] for i in range(last + 1)
    ] + [0]
    assert levels[0] == z and sum(levels[1:]) == layers
    widths = [x - y for x, y in pairwise(levels)]
    assert min(widths) > 0 and widths[0] == 640161521829
    price = max(v * GAMMA, 2 * last * (A + GAMMA))
    assert price == 614073201481
    target = surplus + (D - 4) * layers
    simple = ceiling(target, (last + 1) * price + (D - 4) * last * (last + 1) // 2)
    assert simple == 8675437566

    def capacity(bound):
        return sum(
            min(bound, width) * (price + (D - 4) * i) for i, width in enumerate(widths)
        )

    low, high = 0, widths[0]
    while high > low:
        mid = (low + high) // 2
        if capacity(mid) >= target:
            high = mid
        else:
            low = mid + 1
    assert capacity(low - 1) < target <= capacity(low)
    assert low == 10909201760 and widths[0] - low == 629252320069
    print(
        "proper dimensions, uniform and capped",
        simple,
        low,
        "rank ceiling",
        widths[0] - low,
    )


def pivot_example(p, x):
    """Order two at X=x, with G=Y1*Y2 and words 0, X, X^2."""
    jets = ((0, 0, 0), (x, 1, 0), (x * x % p, 2 * x % p, 1))
    assert all((x - a) % p for a in range(7))
    assert all((jets[i][1] * jets[i][2] % p != 0) == (i == 2) for i in range(3))

    def monomials(degree):
        return [e for e in product(range(degree + 1), repeat=3) if sum(e) <= degree]

    def row(columns, word, alpha=(0, 0, 0)):
        return [
            prod(
                comb(b, a) * pow(y, b - a, p) if b >= a else 0
                for b, a, y in zip(beta, alpha, jets[word], strict=True)
            )
            % p
            for beta in columns
        ]

    def insert(basis, vector):
        for i in range(len(vector)):
            a = vector[i]
            if not a:
                continue
            if i not in basis:
                inv = pow(a, -1, p)
                basis[i] = [u * inv % p for u in vector]
                return True
            vector = [(u - a * v) % p for u, v in zip(vector, basis[i], strict=True)]
        return False

    for v in range(2, 8):
        columns = monomials(v)
        basis = {}
        for word in range(3):
            insert(basis, row(columns, word))
        required = len(basis)
        defects = extra = 0
        for i in range(v // 2 + 1):
            degree = v - 2 * i
            layer = monomials(degree)
            relative = {}
            insert(relative, row(layer, 2))
            for word, order in ((0, 2 * i), (1, i)):
                if not insert(relative, row(layer, word)) or i == 0:
                    continue
                before = len(basis)
                for alpha in monomials(order):
                    if sum(alpha) == order:
                        insert(basis, row(columns, word, alpha))
                assert len(basis) > before
                required += 1
                extra += len(basis) - before - 1
            defects += (
                len(layer) - len(relative) - len(monomials(degree - 2)) + (degree >= 2)
            )
        assert required + defects == len(columns)
        assert extra + len(columns) - len(basis) == defects
        for alpha in columns:
            insert(basis, row(columns, 0, alpha))
        assert len(basis) == len(columns)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    raw.check_family()
    for spec, expected in CROSSINGS:
        result = crossing(spec, expected)
        if spec == PRIMARY:
            primary(*result)
    for p in (101, 65537, 2147483647, raw.PRIME):
        for x in (8, 16, 24):
            pivot_example(p, x)
    print("72 finite-field pivot checks passed")


if __name__ == "__main__":
    verify()
