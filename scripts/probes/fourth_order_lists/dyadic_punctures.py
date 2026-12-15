"""Exact checks for dyadic-punctures.md. Run with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod

RATES = (2, 4, 8, 16)


def constants(s):
    assert s >= 2
    terms = factorial(s + 1) * prod(comb(s, i) for i in range(s + 1))
    directions = 3 ** (s * (s - 1))
    column = (s * (s + 1) * terms**2) ** s
    return terms, directions, column


def ratio(n, k, s, b, r=2):
    """Unrounded non-singleton term divided by binom(n,k+1)/n."""
    assert n > 0 and n & (n - 1) == 0 and 1 <= k <= n - 2
    assert b > 0 and n % b == 0 and n // b >= 4 and 2 <= r <= n - k
    _, directions, column = constants(s)
    m = (n - k) // (2 * b)
    assert m >= s + directions and k + 2 > directions and k + s + 1 <= n
    weight = (
        (k + 2 - directions)
        * prod(m - i for i in range(s - 1))
        * (m - s + 1 - directions)
    )
    row = Fraction(weight * comb(k + r, r - 1), k + 2)
    assert row == Fraction(weight * comb(k + r, r - 2), r - 1)
    return (
        b
        * column
        * n
        / row
        * prod(Fraction(n - k - 1 - i, k + 2 + i) for i in range(s))
    )


def savings(bits, s, factor):
    """Choose the first dyadic b >= factor * log2(R), without logs."""
    n = 1 << bits
    terms, directions, _ = constants(s)
    b = 1
    while (1 << b) < terms**factor:
        b *= 2
    assert factor in (1, 4) and terms <= 1 << b
    assert (s - 1) ** (s - 1) < directions**2 < n**2
    gains = []
    for d in RATES:
        value = ratio(n, n // d, s, b)
        gain = (value.denominator // value.numerator).bit_length() - 1
        assert gain >= 0 and value * (1 << gain) <= 1 < value * (2 << gain)
        gains.append(gain)
        if bits == 128:
            assert value * n**2 * (1 << 30) < 1
    return b, gains


def pair_checks():
    n = 1 << 30
    rows = []
    for d, b in zip(RATES, (1, 1, 2, 4), strict=True):
        k = n // d
        e = n - k - 2
        assert e > 4 * b and (k + 3) * (e - 4 * b) >= 8 * (e - 2 * b)
        value = Fraction(
            6 * b**2 * n * (n - k - 1) * (n - k - 2),
            (k + 2) * (k + 3) * e * (e - 2 * b) * (k + 1),
        )
        # H(1/d) > 5/16 and H(1/d) > log2(54)/(8b) + 1/16.
        entropy_power = Fraction(d**d, (d - 1) ** (d - 1))
        assert entropy_power**16 > 2 ** (5 * d)
        assert entropy_power ** (16 * b) > 54 ** (2 * d) * 2 ** (d * b)
        rows.append((d, b, ceil(value * n**2)))
    assert [row[2] for row in rows] == [48, 384, 12288, 393216]
    return rows


def determinant(rows):
    return sum(
        (-1) ** sum(i > j for i, j in combinations(order, 2))
        * prod(row[j] for row, j in zip(rows, order, strict=True))
        for order in permutations(range(len(rows)))
    )


def cofactors(rows):
    return tuple(
        (-1) ** j * determinant([row[:j] + row[j + 1 :] for row in rows])
        for j in range(len(rows) + 1)
    )


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cubic_directions():
    rows = list(product((-1, 0, 1), repeat=3))
    directions = set()
    for pair in product(rows, repeat=2):
        v = cofactors(pair)
        assert all(dot(row, v) == 0 for row in pair)
        if any(v):
            directions.add(v)
    assert len(directions) == 68 and max(abs(i) for v in directions for i in v) == 2
    return directions


def row_control(directions):
    """Differentiate the punctured locator directly, including degenerate tuples."""
    p = 257
    sites = [pow(3, 8 * i, p) for i in range(32)]
    assert len(set(sites)) == 32
    marked, errors = sites[:10], sites[15:21]

    def locator(sites, t):
        return prod(t - u for u in sites) % p

    a, b, c = errors[:3]
    labels = dict(zip(errors, (b - c, c - a, a - b, 1, 2, 3), strict=True))
    residual = {u: labels[u] * locator(marked, u) * pow(u, -1, p) % p for u in errors}
    assert all(residual.values())
    tuples = list(permutations(errors, 3))
    direct = {}
    for sites in tuples:
        for x in marked:
            column = (set(marked) - {x}) | set(sites)
            direct[sites, x] = tuple(
                -u
                * residual[u]
                * locator(set(sites) - {u}, u)
                * pow(locator(column - {u}, u), -1, p)
                % p
                for u in sites
            )
    bad = set()
    for v in directions:
        free = next(i for i, t in enumerate(v) if t)
        projections = set()
        for sites in tuples:
            intercept = dot(v, [u * labels[u] for u in sites])
            slope = dot(v, [labels[u] for u in sites])
            zeros = 0
            for x in marked:
                value = dot(v, direct[sites, x]) % p
                assert (value + intercept - x * slope) % p == 0
                zeros += value == 0
            if zeros > 1:
                assert zeros == len(marked) and slope % p == intercept % p == 0
                projected = sites[:free] + sites[free + 1 :]
                assert projected not in projections
                projections.add(projected)
                bad.add(sites)
    assert 0 < len(bad) < len(tuples)
    return len(bad)


def column_control(directions):
    """Check determinant pairing on a cubic slice over the order-eight subgroup."""
    p, M = 65537, 8
    g = pow(3, (p - 1) // M, p)
    assert pow(g, 4, p) == p - 1 and 216**2 < p < 216**4

    def row(exponents):
        a, b, c = (pow(g, i, p) for i in exponents)
        return tuple(z % p for z in (-a * b * c, a * b + a * c + b * c, -a - b - c, 1))

    basis = ((0, 1, 2), (0, 3, 4), (1, 3, 6))
    normal = cofactors(list(map(row, basis)))
    assert any(z % p for z in normal)
    members = admissible = 0
    for t in combinations(range(M), 3):
        rows = [*basis, t]
        if dot(normal, row(t)) % p:
            continue
        members += 1
        assert determinant([row(tuple(-i for i in u)) for u in rows]) % p == 0
        # Fold signs into the exponent, storing the powers of the variable row.
        terms = defaultdict(list)
        for order in permutations(range(4)):
            parity = sum(i > j for i, j in combinations(order, 2))
            choices = [list(combinations(range(3), 3 - j)) for j in order]
            # The product of the four coefficient signs is (-1)^6.
            for indices in product(*choices):
                power = sum(
                    u[i] for u, idx in zip(rows, indices, strict=True) for i in idx
                )
                terms[(power + 4 * parity) % M].append(
                    tuple(int(i in indices[-1]) for i in range(3))
                )
        assert sum(map(len, terms.values())) == 216
        differences = []
        for i in range(4):
            for left, right in zip(terms[i], terms[i + 4], strict=True):
                differences.append(
                    tuple(x - y for x, y in zip(left, right, strict=True))
                )
        a, b, c = (pow(g, i, p) for i in t)
        gradient = tuple(
            -normal[0] * a * b * c + normal[1] * u * (a + b + c - u) - normal[2] * u
            for u in (a, b, c)
        )
        for v in directions:
            if all(dot(v, r) == 0 for r in differences):
                assert dot(v, gradient) % p == 0
        if all(dot(v, gradient) % p for v in directions):
            admissible += 1
            assert any(
                determinant(triple) for triple in combinations(set(differences), 3)
            )
    assert (members, admissible) == (5, 2)
    return members, admissible


def verify():
    table = []
    for bits, s in ((64, 3), (96, 3), (128, 3), (256, 4), (1024, 8), (4096, 16)):
        table.append((bits, s, savings(bits, s, 1), savings(bits, s, 4)))
    assert constants(3) == (216, 729, 175495605123022848)
    # Recompute the unshortened binomial ratio at every agreement level.
    n, k, s, b = 64, 32, 2, 1
    _, v, column = constants(s)
    m = (n - k) // 2
    for r in range(2, n - k + 1):
        direct = Fraction(
            b * column * n * comb(n, k + s + 1) * (k + 2),
            comb(n, k + 1) * (k + 2 - v) * m * (m - 1 - v) * comb(k + r, r - 1),
        )
        assert ratio(n, k, s, b, r) == direct
    directions = cubic_directions()
    return {
        "savings": table,
        "pairs": pair_checks(),
        "directions": len(directions),
        "bad_triples": row_control(directions),
        "cubic_slice": column_control(directions),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
