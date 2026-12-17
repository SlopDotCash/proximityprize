#!/usr/bin/env python3
"""Certify the characteristic-zero degeneracy of the nonfaithful affine census."""

import argparse
from itertools import combinations, permutations
from math import gcd, isqrt
from pathlib import Path

from probe_quarter_sixteen_splines import nullspace

EDGES = tuple(combinations(range(4), 2))
TRIANGLES = tuple(combinations(range(4), 3))
P = 2**64 - 2**32 + 1


def plain_decimal(value, number):
    """Parse a census integer in the producer's plain decimal spelling.

    The affine probe prints integers with std::cout, so a census field
    is ASCII digits with no sign, leading zero, underscore, or other
    digit script. Bare int() would also accept spellings such as
    '+1', '01', '1_0', and non-ASCII digits in this certificate file.
    """
    if (not value.isascii() or not value.isdigit()
            or (len(value) > 1 and value[0] == '0')):
        raise ValueError(
            f'line {number}: non-canonical integer {value!r} in census')
    return int(value)


def require(condition, message):
    """Keep certificate checks active under python -O and -OO."""
    if not condition:
        raise ValueError(message)


def check_prime():
    factors = [2, 3, 5, 17, 257, 65537]
    require(P-1 == 2**32 * 3 * 5 * 17 * 257 * 65537,
            'incorrect factorization of P-1')
    require(all(all(q % d for d in range(2, isqrt(q)+1)) for q in factors),
            'non-prime factor of P-1')
    # These conditions give a unit of order P-1 modulo P, proving primality.
    require(pow(7, P-1, P) == 1,
            'order test failed')
    require(all(gcd(pow(7, (P-1)//q, P)-1, P) == 1 for q in factors),
            'generator test failed')


def orbit(masks):
    sites = [[i for i in range(32) if m >> i & 1] for m in masks]
    labels = [tuple(EDGES.index(tuple(sorted((perm[a], perm[b])))) for a, b in EDGES)
              for perm in permutations(range(4))]
    for u in range(1, 32, 2):
        scaled = [sum(1 << ((u*i) % 32) for i in block) for block in sites]
        for b in range(32):
            shift = [((m << b) | (m >> (32-b))) & (2**32-1) for m in scaled]
            for perm in labels:
                yield tuple(shift[e] for e in perm)


def forced_triangle(masks):
    zeta = pow(7, (P-1)//32, P)
    require(pow(zeta, 16, P) == P-1,
            'invalid order-32 root')
    common = set(TRIANGLES)
    for u in range(1, 32, 2):
        z = pow(zeta, u, P)
        rows = []
        for mask, (a, b) in zip(masks, EDGES):
            for i in range(32):
                if mask >> i & 1:
                    row = [0]*24
                    for h, sign in ((a, 1), (b, -1)):
                        if h:
                            for d in range(8):
                                row[(h-1)*8+d] = sign * pow(z, (i*d) % 32, P) % P
                    rows.append(row)
        kernel = nullspace(rows, P)
        require(len(kernel) == 2,
                'incorrect kernel dimension')
        # Head zero was translated away. At X=0 the other head values are
        # exactly the first coefficient of each of the remaining three blocks.
        x, y = ([0] + [v[j] for j in (0, 8, 16)] for v in kernel)
        common &= {(a, b, c) for a, b, c in TRIANGLES
                   if ((x[b]-x[a])*(y[c]-y[a]) - (x[c]-x[a])*(y[b]-y[a])) % P == 0}
    require(common,
            'no common collinear triangle')
    return min(common)


def verify(file):
    check_prime()
    masks = set()
    total = cases = entries = 0
    for number, line in enumerate(file.read_text(encoding='utf-8').splitlines(), 1):
        parts = line.split()
        if not parts:
            continue
        if parts[0] == 'layout':
            layout = tuple(plain_decimal(v, number) for v in parts[1:])
            require(len(layout) == 6 and all(0 <= m < 2**32 for m in layout)
                    and sum(m.bit_count() for m in layout) == 28,
                    f'line {number}: invalid 32-site layout')
            masks.add(layout)
            entries += 1
        else:
            expected = {'cyclic': 5, 'Klein': 7}.get(parts[0])
            require(len(parts) == expected and parts[-2] == 'survivors',
                    f'line {number}: invalid case summary')
            require(all(0 <= plain_decimal(value, number) < 32
                        for value in parts[1:-2]),
                    f'line {number}: invalid affine parameter')
            count = plain_decimal(parts[-1], number)
            require(count >= 0 and entries == total + count,
                    f'line {number}: survivor count does not match preceding layouts')
            total += count
            cases += 1
    require(cases == 22 and entries == total == 142 and len(masks) == 125,
            'expected 22 cases, 142 entries and 125 distinct layouts')
    results = []
    while masks:
        representative = min(masks)
        triangle = forced_triangle(representative)
        results.append((representative, triangle))
        masks.difference_update(orbit(representative))
    classes = len(results)
    require(classes == 16, 'expected 16 affine and vertex orbits')
    for representative, triangle in results:
        print(f'{representative} forces a collinear triple {triangle} at zero')
    print(f'Certified {classes} affine and vertex orbits from {entries} representative records.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__,
                                     allow_abbrev=False)
    parser.add_argument('census', type=Path, help='output of the affine probe with --nonfaithful')
    census = parser.parse_args().census
    try:
        verify(census)
    except (AssertionError, OSError, ValueError) as error:
        parser.error(f"invalid census {census}: {error}")
