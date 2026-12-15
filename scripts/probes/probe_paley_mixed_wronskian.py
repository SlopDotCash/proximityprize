"""Exact mixed Wronskian example on eight sites in the prime field of order 43."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import permutations
from math import comb

P = 43
SITES = (9, 10, 13, 14, 15, 16, 23, 24)
D = 44


def power(a, e):
    """Coefficients of (X+a)^e in ascending order."""
    return [comb(e, j) * pow(a, e - j, P) % P for j in range(e + 1)]


def product(f, g):
    result = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            result[i + j] = (result[i + j] + a * b) % P
    return result


def derivative(f):
    return [j * f[j] % P for j in range(1, len(f))]


def wronskian(u, v):
    f = power(u, 22)
    g = power(v, 23)
    left = product(f, derivative(g))
    right = product(derivative(f), g)
    return [(a - b) % P for a, b in zip(left, right, strict=True)]


def solve(matrix, target):
    """Gauss-Jordan elimination of a square system over the prime field."""
    m = [list(row) + [rhs] for row, rhs in zip(matrix, target, strict=True)]
    det = 1
    for i in range(len(m)):
        pivot = next(j for j in range(i, len(m)) if m[j][i])
        if i != pivot:
            m[i], m[pivot] = m[pivot], m[i]
            det = -det
        det = det * m[i][i] % P
        inverse = pow(m[i][i], -1, P)
        m[i] = [inverse * x % P for x in m[i]]
        for j, row in enumerate(m):
            if j != i:
                m[j] = [(a - row[i] * b) % P for a, b in zip(row, m[i], strict=True)]
    return det, [row[-1] for row in m]


def main():
    assert all(pow(a + t, (P - 1) // 2, P) == 1 for a in SITES for t in (0, 1))
    pairs = list(permutations(SITES, 2))[: D + 1]
    columns = [wronskian(*pair) for pair in pairs]
    assert all(len(c) == D + 1 and c[-1] == 1 for c in columns)
    matrix = list(zip(*columns, strict=True))
    target = product(power(0, 22), power(-1, 22))
    det, solution = solve(matrix, target)
    assert det == 10
    reconstructed = [sum(a * x for a, x in zip(row, solution, strict=True)) % P
                     for row in matrix]
    assert reconstructed == target
    print(f"p={P}, distinct ordered pairs={len(pairs)}, determinant={det}")
    print("Degree 44, exact orders 22 at zero and 22 at one, slack 0")
    print("Weights in lexicographic order:", *solution)


if __name__ == "__main__":
    main()
