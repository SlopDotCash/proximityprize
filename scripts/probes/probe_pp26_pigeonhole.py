#!/usr/bin/env python3
"""Exact regression checks for short integer kernels and omission ranks.

Only Python integers and Fraction are used. The universal results are proved in
PrizePigeonhole.lean; these finite checks are independent computational evidence.
Run: python3 scripts/probes/probe_pp26_pigeonhole.py
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def original_row_basis(rows):
    """Return independent ORIGINAL rows, selected by exact elimination."""
    echelon = []
    selected = []
    for row in rows:
        reduced = list(map(Fraction, row))
        for pivot, base in echelon:
            coefficient = reduced[pivot]
            reduced = [x - coefficient * y for x, y in zip(reduced, base, strict=True)]
        pivot = next((i for i, x in enumerate(reduced) if x), None)
        if pivot is not None:
            scale = reduced[pivot]
            echelon.append((pivot, [x / scale for x in reduced]))
            selected.append(tuple(row))
    return selected


def primitive(vector):
    divisor = 0
    for coefficient in vector:
        divisor = gcd(divisor, coefficient)
    assert divisor > 0
    return tuple(coefficient // divisor for coefficient in vector)


def collision_kernel(rows, ncols, height, radius):
    """Construct the pigeonhole witness; fail if the stated hypothesis is false."""
    assert all(len(row) == ncols for row in rows)
    assert all(abs(x) <= radius for row in rows for x in row)
    basis = original_row_basis(rows)
    rank = len(basis)
    assert (2 * ncols * radius * height + 1) ** rank < (height + 1) ** ncols
    outputs = {}
    for point in product(range(height + 1), repeat=ncols):
        image = tuple(dot(row, point) for row in basis)
        assert all(abs(x) <= ncols * radius * height for x in image)
        if image in outputs:
            other = outputs[image]
            difference = tuple(x - y for x, y in zip(point, other, strict=True))
            assert any(difference)
            witness = primitive(difference)
            assert max(map(abs, witness)) <= height
            assert all(dot(row, witness) == 0 for row in rows)
            assert gcd(*witness) == 1
            # Deliberately include characteristics much smaller than the height.
            for prime in (2, 3, 5, 101):
                assert any(x % prime for x in witness)
                assert all(dot(row, witness) % prime == 0 for row in rows)
            return witness
        outputs[image] = point
    raise AssertionError("Strict pigeonhole inequality produced no collision")


def check_integer_kernels():
    checked = 0
    for ncols in range(1, 5):
        collision_kernel([], ncols, 1, 0)
        checked += 1
        for row in product(range(-2, 3), repeat=ncols):
            radius = max(map(abs, row))
            rank = int(any(row))
            if 2 * rank > ncols:
                continue
            height = max(1, 2 * ncols * radius)
            # Dependence and repeated rows must not change the exponent.
            rows = [row, tuple(-x for x in row), (0,) * ncols, row]
            collision_kernel(rows, ncols, height, radius)
            checked += 1
    # Every 2-by-4 integer matrix with entries in {-1,0,1}, including dependent rows.
    for flat in product((-1, 0, 1), repeat=8):
        rows = [flat[:4], flat[4:]]
        collision_kernel(rows, 4, 8, 1)
        checked += 1
    # Strictness is essential: A=0 gives equal box sizes but no nonzero short vector.
    assert (2 * 1 * 0 * 0 + 1) ** 0 == (0 + 1) ** 1
    assert list(product(range(1), repeat=1)) == [(0,)]
    # Removing a common factor is essential for arbitrary characteristic.
    assert not any(x % 2 for x in (2, -2, 0))
    assert any(x % 2 for x in primitive((2, -2, 0)))
    return checked


def forbidden_ratios(tau, weights, height, prime):
    forbidden = set()
    weighted_sites = [t * weight % prime for t, weight in zip(tau, weights, strict=True)]
    for coefficients in product(range(-height, height + 1), repeat=len(tau)):
        x = dot(coefficients, weights) % prime
        if x:
            y = dot(coefficients, weighted_sites) % prime
            forbidden.add(y * pow(x, -1, prime) % prime)
    return forbidden


def greedy_tuple(prime, ncols=4, height=8, omission=0):
    """Arrange one genuine rank-one omission: (tau_j-omission)*weight_j=1."""
    tau, weights = [], []
    for _ in range(ncols):
        forbidden = forbidden_ratios(tau, weights, height, prime)
        site = next(t for t in range(1, prime) if t != omission and t not in forbidden)
        tau.append(site)
        weights.append(pow((site - omission) % prime, -1, prime))
    assert len(set(tau)) == ncols
    for i, site in enumerate(tau):
        assert site not in forbidden_ratios(tau[:i], weights[:i], height, prime)
    return tau, weights


def omission_on_line(tau, weights, row, prime):
    """Solve x*weights - tau*weights = a*row exactly, returning x if it exists."""
    weighted_sites = [t * weight % prime for t, weight in zip(tau, weights, strict=True)]
    for i in range(len(row)):
        for j in range(i):
            determinant = (weights[i] * row[j] - weights[j] * row[i]) % prime
            if determinant:
                inverse = pow(determinant, -1, prime)
                x = (weighted_sites[i] * row[j] - weighted_sites[j] * row[i]) * inverse % prime
                a = (
                    (weights[j] * weighted_sites[i] - weights[i] * weighted_sites[j])
                    * inverse
                    % prime
                )
                if all(
                    (x * weight - y - a * v) % prime == 0
                    for weight, y, v in zip(weights, weighted_sites, row, strict=True)
                ):
                    return x
                return None
    # Row lies on the weights line, which cannot contain a derivative row at
    # distinct sites. This also handles the all-zero row.
    assert any(
        (weighted_sites[i] * weights[0] - weighted_sites[0] * weights[i]) % prime
        for i in range(1, len(row))
    )
    return None


def check_omissions():
    checked = 0
    reports = []
    for prime in (10007, 65537, 1000003):
        assert is_prime(prime)
        for marked_site in (0, 7):
            tau, weights = greedy_tuple(prime, omission=marked_site)
            successful = set()
            for row in product((-1, 0, 1), repeat=4):
                x = omission_on_line(tau, weights, row, prime)
                if x is not None:
                    successful.add(x)
                checked += 1
            # This covers every rational rank <= 1 matrix of height <= 1:
            # its reduced span lies in the reduction of one original row line.
            assert successful == {marked_site}, (prime, tau, successful)
            reports.append((prime, marked_site, tuple(tau)))
    return checked, reports


def check_half_rank_arithmetic():
    checked = 0
    for ncols in range(1, 41):
        for radius in range(6):
            height = max(1, 2 * ncols * radius)
            for rank in range(ncols // 2 + 1):
                assert (2 * ncols * radius * height + 1) ** rank < (height + 1) ** ncols
                checked += 1
    return checked


def main():
    kernels = check_integer_kernels()
    arithmetic = check_half_rank_arithmetic()
    omissions, reports = check_omissions()
    print(f"PASS: {kernels} exact integer kernel instances")
    print(f"PASS: {arithmetic} exact half-rank cardinality comparisons")
    print(f"PASS: {omissions} bounded row lines across six greedy tuples")
    for prime, marked_site, tau in reports:
        print(f"  p={prime}, unique low-rank omission={marked_site}, sites={tau}")
    print("Universal results: Lean proofs. Enumerations above: finite exact evidence.")


if __name__ == "__main__":
    main()
