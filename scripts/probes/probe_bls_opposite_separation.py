"""Check actual opposite-value separation with integer arithmetic only."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_bls_opposite_separation.py")


import json
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
INDEX = 2066103864267099934576922052815691673739965068858630681252593664
D = 2**64
Q = 2**24


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def check_logs(logs):
    """The same prime-power checks certify primality and the projected logs."""
    assert pow(7, P - 1, P) == 1 and (P - 1) % 2**30 == 0
    root = pow(7, (P - 1) // 256, P)
    assert pow(root, 128, P) == P - 1
    units = []
    for j in range(1, 64):
        x = pow(root, j, P)
        units.append(pow((1 + x) * pow(1 - x, -1, P), 4, P))
    modulus = 1
    for q, e, row in logs:
        assert type(q) is int and type(e) is int and e > 0
        assert q >= 2 and all(q % i for i in range(2, isqrt(q) + 1))
        m = q**e
        assert (P - 1) % m == 0 and gcd(modulus, m) == 1
        modulus *= m
        assert gcd(pow(7, (P - 1) // q, P) - 1, P) == 1
        g = pow(7, (P - 1) // m, P)
        assert pow(g, m, P) == 1 and pow(g, m // q, P) != 1
        assert len(row) == 63 and all(type(x) is int for x in row)
        assert all(
            pow(u, (P - 1) // m, P) == pow(g, a, P)
            for u, a in zip(units, row, strict=True)
        )
    assert modulus**2 > P


def check_basis(n, basis, logs):
    """Certify membership and index. Return the fraction-free Gram table."""
    assert len(basis) == n
    assert all(len(row) == n and all(type(x) is int for x in row) for row in basis)
    index = 1
    for q, e, row in logs:
        m = q**e
        weights = row if n == 63 else row[1::2]
        assert all(dot(b, weights) % m == 0 for b in basis)
        index *= m // gcd(m, *weights)
    assert index == INDEX
    table = [[dot(a, b) for b in basis] for a in basis]
    prev = 1
    minimum = index**2
    for k, line in enumerate(table):
        pivot = line[k]
        assert pivot > 0
        minimum = min(minimum, pivot // prev)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = table[i][j] * pivot - table[i][k] * line[j]
                table[i][j], rem = divmod(value, prev)
                assert not rem
        prev = pivot
    assert prev == index**2
    print("dimension, index, squared length floor", n, index, minimum, flush=True)
    if n == 31:
        assert minimum >= 4009 > 31 * 4**2
    return table


def enumerate_short(table, radius):
    """Outer search with each spent squared length rounded down at scale 4096."""
    scale = 4096
    n = len(table)
    x = [0] * n
    nodes = 0

    def visit(k, remaining):
        nonlocal nodes
        nodes += 1
        row = table[k]
        m = row[k]
        den = m * (table[k - 1][k - 1] if k else 1)
        shift = sum(row[j] * x[j] for j in range(k + 1, n))
        bound = isqrt(remaining * den // scale)
        for i in range(-((bound + shift) // m), (bound - shift) // m + 1):
            x[k] = i
            if k:
                visit(k - 1, remaining - (shift + i * m) ** 2 * scale // den)
            else:
                assert not any(x)

    visit(n - 1, radius * scale)
    print("squared radius, enumeration nodes", radius, nodes, flush=True)
    return nodes


@cache
def cosine(j):
    """Enclose D cos(2 pi j/128) using signed half angles."""
    j %= 128
    if j == 0:
        return D, D
    if j > 64:
        return cosine(128 - j)
    if j > 32:
        lo, hi = cosine(64 - j)
        return -hi, -lo
    if j == 32:
        return 0, 0
    lo, hi = cosine(2 * j)
    return isqrt((D + lo) * D // 2), isqrt((D + hi) * D // 2) + 1


def cot_upper(j):
    x = cosine(j)[1]
    assert -D < x < D
    return Q * (D + x) ** 2 // (D - x) ** 2 + 1


def norm_bound():
    """All signed triples. Reciprocal fourth powers use the complementary angle."""
    columns = {
        j: [cot_upper(a * j if j > 0 else 64 + a * j) for a in range(1, 64, 2)]
        for j in range(-31, 32)
        if j
    }
    largest = count = 0
    for i, j, k in combinations(range(1, 32), 3):
        for a, b, c in product((i, -i), (j, -j), (k, -k)):
            num = prod(
                Q**3 + x * y * z
                for x, y, z in zip(columns[a], columns[b], columns[c], strict=True)
            )
            largest = max(largest, num)
            count += 1
    assert count == 35960 and largest < Q**96 * 2**225 and 2**225 < P
    print(
        "signed triples, norm below power of two", count, largest.bit_length() - 24 * 96
    )


def pole_point():
    """Inputs from sponsor_ceilings/pole_palette.py and pole_palette_tail.py."""
    h = 2**22
    top = 39450243506692381201180188937362166646904
    tail = 372530555104058235897641154300542976
    profiles = 159868837758
    count = 15981
    assert 24 * 23 // 2 > 253 - 3 + 1 and h // (2 * count) == 131
    assert top > 256 * (P // 2**128)
    mass = Fraction(h, 132)
    assert mass < 2 * count
    bound = (2 * top - (2 * count - mass) * tail) / 512 + (h // 131) * Fraction(
        148, 132
    ) * profiles * 2**64
    assert int(bound) == 154072339674379534521452940825949459208 < P // 2**128
    print("132-site pole-assisted cap", int(bound), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = json.loads(Path(__file__).with_name("bls_opposite_units.json").read_text())
    logs = data["logs"]
    check_logs(logs)
    check_basis(31, data["basis31"], logs)
    pole_point()
    norm_bound()
    table = check_basis(63, data["basis63"], logs)
    assert enumerate_short(table, 80) == 1148589


if __name__ == "__main__":
    main()
