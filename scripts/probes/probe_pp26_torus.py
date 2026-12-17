#!/usr/bin/env python3
"""Exact regressions for finite linear orbits and cyclotomic ratio spaces.

Python standard library only. Checks are active under -O. Finite censuses are
explicitly bounded; no sample maximum is used for an infinite theorem.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random
import json

PRIMES = {
    "P1": 365375409332725729550921208179070755120141565953,
    "P2": 730750818665451459101842416358141509841924915201,
    "BLS": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
}


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rref(rows, n, p=None):
    a = [[x % p for x in row] if p else [Fraction(x) for x in row] for row in rows]
    k = 0
    for j in range(n):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        inv = pow(a[k][j], -1, p) if p else 1 / a[k][j]
        a[k] = [(x * inv) % p if p else x * inv for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                c = a[i][j]
                a[i] = [
                    ((x - c * y) % p if p else x - c * y) for x, y in zip(a[i], a[k])
                ]
        k += 1
    return tuple(tuple(row) for row in a[:k])


def intersection_dim(a, b, n, p=None):
    return len(a) + len(b) - len(rref(a + b, n, p))


def shift(row, modulus, p=None):
    """Multiply by X modulo a monic polynomial (its leading 1 is omitted)."""
    out = [(row[j - 1] if j else 0) - row[-1] * modulus[j] for j in range(len(row))]
    return tuple(x % p for x in out) if p else tuple(out)


def orbit(space, modulus, order, p=None):
    out = []
    a = space
    for _ in range(order):
        out.append(a)
        a = rref([shift(row, modulus, p) for row in a], len(modulus), p)
    check(a == space, "claimed orbit period")
    return out


def all_subspaces(n, p):
    """Every RREF exactly once, in all dimensions."""
    for k in range(n + 1):
        for pivots in combinations(range(n), k):
            slots = [
                (i, j)
                for i, b in enumerate(pivots)
                for j in range(b + 1, n)
                if j not in pivots
            ]
            for values in product(range(p), repeat=len(slots)):
                rows = [[0] * n for _ in range(k)]
                for i, j in enumerate(pivots):
                    rows[i][j] = 1
                for (i, j), x in zip(slots, values):
                    rows[i][j] = x
                yield tuple(tuple(row) for row in rows)


def units(n, indices):
    return tuple(tuple(int(i == j) for j in range(n)) for i in indices)


def dyadic_order(p, m):
    check(p % 2 == 1 and m >= 2 and m & (m - 1) == 0, "dyadic order inputs")
    d = 1
    while pow(p, d, m) != 1:
        d *= 2
        check(d <= m, "multiplicative order termination")
    check(d == 1 or pow(p, d // 2, m) != 1, "minimal multiplicative order")
    return d


def root_of_unity(p, n):
    check((p - 1) % n == 0, "root order divides field order minus one")
    for seed in range(2, 1000):
        z = pow(seed, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            check(pow(z, n, p) == 1, "root exact order")
            return z
    raise ArithmeticError("generator search exhausted")


def rational_checks():
    rng = Random(26631)
    tests = 0
    for m in (4, 8, 16):
        n = m // 2
        modulus = (1,) + (0,) * (n - 1)
        for _ in range(32):
            u, v = rng.randrange(n + 1), rng.randrange(n + 1)
            a = rref([[rng.randrange(-2, 3) for _ in range(n)] for _ in range(u)], n)
            b = rref([[rng.randrange(-2, 3) for _ in range(n)] for _ in range(v)], n)
            dims = [intersection_dim(c, b, n) for c in orbit(a, modulus, m)]
            check(sum(dims) <= 2 * len(a) * len(b), "rational weighted orbit bound")
            tests += 1
    n = 16
    a, b = units(n, (0, 1, 2)), units(n, (0, 3, 6, 9))
    dims = [intersection_dim(c, b, n) for c in orbit(a, (1,) + (0,) * 15, 32)]
    check(sum(dims) == sum(d > 0 for d in dims) == 24, "sharp rational count")
    a = b = units(8, (0, 2, 4, 6))
    dims = [intersection_dim(c, b, 8) for c in orbit(a, (1,) + (0,) * 7, 16)]
    check(
        sum(dims) == 32 and sum(d > 0 for d in dims) == 8,
        "weighted bound strengthens nonzero intersection count",
    )
    return {
        "random_exact_pairs": tests,
        "sharp_count": 24,
        "multiplicity_example": {"count": 8, "mass": 32},
    }


def exhaustive_module(modulus, m, d):
    p, n = 3, len(modulus)
    for basis_row in units(n, range(n)):
        row = basis_row
        for j in range(1, m + 1):
            row = shift(row, modulus, p)
            if j == m // 2:
                check(
                    row == tuple(-x % p for x in basis_row),
                    "primitive generator half-order",
                )
        check(row == basis_row, "generator has the stated linear order")
    spaces = list(all_subspaces(n, p))
    index = {a: i for i, a in enumerate(spaces)}
    check(len(index) == len(spaces) == 212, "complete four-dimensional RREF census")
    indices = [[index[b] for b in orbit(a, modulus, m, p)] for a in spaces]
    intersections = [[intersection_dim(a, b, n, p) for b in spaces] for a in spaces]
    for i, a in enumerate(spaces):
        for j, b in enumerate(spaces):
            mass = sum(intersections[k][j] for k in indices[i])
            check(d * mass <= m * len(a) * len(b), "minimal invariant dimension bound")
    cyclic_dims = []
    for row in product(range(p), repeat=n):
        if not any(row):
            continue
        a, powers = row, []
        for _ in range(m):
            powers.append(a)
            a = shift(a, modulus, p)
        cyclic_dims.append(len(rref(powers, n, p)))
    check(min(cyclic_dims) == d, "actual minimum cyclic dimension")
    return {
        "subspaces": len(spaces),
        "ordered_pairs": len(spaces) ** 2,
        "minimum_cyclic_dimension": min(cyclic_dims),
    }


def finite_characteristic_checks():
    # X^4+X^2+2 divides Phi_16; ord_16(3)=4 proves irreducibility.
    f, other = (2, 0, 1, 0, 1), (2, 0, 2, 0, 1)
    coefficients = [0] * 9
    for i, x in enumerate(f):
        for j, y in enumerate(other):
            coefficients[i + j] = (coefficients[i + j] + x * y) % 3
    check(coefficients == [1] + [0] * 7 + [1], "cyclotomic factorization")
    check(dyadic_order(3, 16) == 4, "irreducible factor degree")
    a, b = units(4, (0, 1)), units(4, (0, 2))
    dims = [intersection_dim(c, b, 4, 3) for c in orbit(a, f[:-1], 16, 3)]
    check(
        dims == [1] * 16 and 16 > 2 * len(a) * len(b),
        "strict characteristic-zero counterexample",
    )
    return {
        "irreducible_F81": exhaustive_module(f[:-1], 16, 4),
        "primitive_regular_F3_M8": exhaustive_module((1, 0, 0, 0), 8, 2),
        "F81_counterexample_dimensions": dims,
    }


def eval_code(sites, k, p, weights=None):
    if weights is None:
        weights = [1] * len(sites)
    return rref(
        [
            [weights[j] * pow(x, i, p) % p for j, x in enumerate(sites)]
            for i in range(k)
        ],
        len(sites),
        p,
    )


def modulate(a, sites, exponent, p):
    return rref(
        [[x * pow(z, exponent, p) % p for x, z in zip(row, sites)] for row in a],
        len(sites),
        p,
    )


def split_balance_checks():
    p, m = 5, 4
    sites = [pow(2, a, p) for a in range(m)]
    spaces = list(all_subspaces(m, p))
    check(len(spaces) == 1120, "split RREF census")
    tests = 0
    for k in (1, 2, 3):
        code = eval_code(sites, k, p)
        for a in spaces:
            mass = sum(
                intersection_dim(modulate(a, sites, j, p), code, m, p) for j in range(m)
            )
            check(mass <= k * len(a), "split Reed-Solomon orbit bound")
            tests += 1
        for mask in range(1 << m):
            support = tuple(i for i in range(m) if mask >> i & 1)
            h = intersection_dim(code, units(m, support), m, p)
            check(
                h == max(0, k + len(support) - m),
                "invariant balance and MDS exact rank",
            )
    line = units(m, (0,))
    mass = sum(
        intersection_dim(modulate(line, sites, j, p), line, m, p) for j in range(m)
    )
    check(mass == m and mass > 1, "unbalanced split eigenline")
    return {
        "all_subspaces": len(spaces),
        "RS_space_pairs": tests,
        "unbalanced_eigenline_mass": mass,
    }


def named_prime_checks():
    rng = Random(26913)
    results = {}
    nprod = 2**30
    for name, p in PRIMES.items():
        z = root_of_unity(p, nprod)
        check(pow(z, nprod // 2, p) == p - 1, "primitive component eigenvalue")
        residue_degrees = [dyadic_order(p, 2**v) for v in range(2, 31)]
        check(
            residue_degrees == [1] * 29, "named prime primitive representation splits"
        )
        z16 = pow(z, nprod // 16, p)
        sites = [pow(z16, a, p) for a in range(16)]
        sharp = []
        for k in (8, 4, 2, 1):
            code = eval_code(sites, k, p)
            a = rref([[pow(x, j, p) for x in sites] for j in (0, k)], 16, p)
            dims = [
                intersection_dim(modulate(a, sites, j, p), code, 16, p)
                for j in range(16)
            ]
            check(
                sum(dims) == sum(x > 0 for x in dims) == 2 * k,
                "sharp split orbit count",
            )
            sharp.append(sum(dims))
            for _ in range(5):
                a = rref([[rng.randrange(p) for _ in sites] for _ in range(3)], 16, p)
                mass = sum(
                    intersection_dim(modulate(a, sites, j, p), code, 16, p)
                    for j in range(16)
                )
                check(mass <= len(a) * k, "named prime arbitrary subspace")
        # A punctured set, with arbitrary nonzero generalized RS multipliers.
        short = sites[:11]
        weights = list(range(1, 12))
        code = eval_code(short, 4, p, weights)
        a = rref([[rng.randrange(p) for _ in short] for _ in range(3)], 11, p)
        mass = sum(
            intersection_dim(modulate(a, short, j, p), code, 11, p) for j in range(16)
        )
        check(11 * mass <= 16 * len(a) * 4, "punctured generalized RS bound")
        valuation = ((p - 1) & -(p - 1)).bit_length() - 1
        results[name] = {
            "v2_p_minus_one": valuation,
            "budget": p // 2**128,
            "primitive_degree_at_2pow30": 1,
            "sharp_order16_counts": sharp,
            "production_two_dimensional_caps": [
                2 * (nprod // d) for d in (2, 4, 8, 16)
            ],
        }
    return results


def gradient_scale_checks():
    def constants(s):
        r = factorial(s + 1) * prod(comb(s, j) for j in range(s + 1))
        a = 4 * s * r
        h = factorial(2 * s) * a ** (2 * s)
        return r, a, h

    r2, a2, h2 = constants(2)
    r3, a3, h3 = constants(3)
    check((r2, a2, h2) == (12, 96, 2038431744), "s=2 height")
    check((r3, a3) == (216, 2592) and h3**16 > 2**256, "s>=3 needs M>=32")
    check(h2**16 > 2**256, "s=2 excludes M>=32")
    n = 2**30
    survivors = []
    for label, p in PRIMES.items():
        check(h2**4 < p and (p > h2**8) == (label == "BLS"), "order 16")
        for d in (2, 4, 8, 16):
            k = n // d
            check(8 * (n - k - 3) - 8 * n < 0, "eta for M<=8")
            eta = Fraction(16 * (n - k - 3), n) - 8
            if p > h2**8 and eta > 0:
                ratio = (
                    Fraction(384 * (n - k - 1) * (n - k - 2), (k + 1) * (k + 2))
                    / eta**2
                )
                check(ratio > 1, "second term dominates the comparison list")
                survivors.append((label, d))
    check(survivors == [("BLS", d) for d in (4, 8, 16)], "surviving order 16")
    return {"H2": h2, "H3": h3, "order_16_survivors": survivors}


def main():
    out = {
        "rational": rational_checks(),
        "finite_characteristic": finite_characteristic_checks(),
        "split_balance": split_balance_checks(),
        "named_fields": named_prime_checks(),
        "gradient_scale": gradient_scale_checks(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
