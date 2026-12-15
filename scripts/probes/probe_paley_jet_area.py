#!/usr/bin/env python3
"""Test two-block Hasse contacts over F_p and F_(p^2), including the point at infinity."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb, prod

from probe_paley_parity_check import forms
from probe_paley_shift_multiplicities import require


def polygon(v, a, b):
    r = max(0, (v - a - b) // 2)
    return [(i * (i + a), (r - i) * (r - i + b)) for i in range(r + 1)]


def twice_area(vertices):
    return sum((x1 - x0) * (y1 + y0) for (x0, y0), (x1, y1) in zip(vertices, vertices[1:]))


def total_tests(p):
    n, d = p + 1, (p - 1) // 2
    columns = [(v, [i for i, x in enumerate(v) if x == 0]) for v in forms(p, 2)]
    columns = [(v, zeros) for v, zeros in columns if len(zeros) != 1]
    count = 0
    for h in range(1, d):
        for A in combinations(range(n), 2 * h):
            area, common = 0, 0
            for col, zeros in columns:
                v = abs(sum(col[i] for i in A))
                a, b = (int(i in A) for i in zeros) if zeros else (1, 1)
                z = a + b
                e = twice_area(polygon(v, a, b))
                require(48 * e == v**4 + (8 - 6 * z) * v**2 - 3 * z * (2 - z), (p, A, col))
                area += e
                t = [((i + 1)**2) // 4 for i in range(v - 1)]
                f = twice_area(list(zip(t, reversed(t))))
                require(48 * f == v**4 - 4 * v**2 + 3 * (v % 2), (p, A, v))
                common += f
                count += 1
            M = h * (d - h)
            require(area == M * (M + h), ("area", p, A))
            require(common == M * (d + 1 - h) * (h - 1), ("common", p, A))
    return count


def field(p):
    # Encode a+b*w by a+p*b, where w^2 is a nonsquare.
    ns = next(x for x in range(2, p) if pow(x, p // 2, p) == p - 1)
    elements = list(range(p * p))
    coords = [(i % p, i // p) for i in elements]
    plus = [[(a + c) % p + p * ((b + d) % p) for c, d in coords] for a, b in coords]
    mul = [[(a*c + ns*b*d) % p + p * ((a*d + b*c) % p)
            for c, d in coords] for a, b in coords]
    conj = [a + p * (-b % p) for a, b in coords]
    return plus, mul, conj


def contact_tests(p, samples):
    plus, mul, conj = field(p)
    d = p // 2
    roots = list(combinations(range(p + 1), 2))  # p denotes infinity only here
    pairs = [(t, s, False) for t, s in roots]
    pairs.extend((t, conj[t], True) for t in range(p, p*p) if t < conj[t])

    def linear(t, u, ext):
        if t == p and not ext:
            return int(u != p)
        if u == p:
            return 1
        return plus[-u % p][t]

    def bracket(x, y):
        if x == p:
            return 1
        if y == p:
            return -1
        return x - y

    def component(A, I):
        return prod(bracket(A[i], A[j]) for i, j in combinations(I, 2)) % p

    def power(x, n):
        v = 1
        for _ in range(n):
            v = mul[v][x]
        return v

    def polynomial(T, S, width):
        return [mul[comb(d, j) % p][mul[power(T, d-j)][power(S, j)]]
                for j in range(min(d, width) + 1)]

    def block(polys, I, width):
        out = [1] + [0] * width
        for i in I:
            new = [0] * (width + 1)
            for j, x in enumerate(polys[i]):
                for k in range(width + 1 - j):
                    new[k+j] = plus[new[k+j]][mul[x][out[k]]]
            out = new
        return out

    checked = balanced_zeros = 0
    for A in samples:
        h = len(A) // 2
        require(1 <= h < d and 2*h == len(A), ("size", p, A))
        partitions = []
        for I in combinations(range(2 * h), h):
            J = tuple(i for i in range(2 * h) if i not in I)
            sign = (-1)**(sum(I) - h*(h-1)//2)
            partitions.append((I, J, sign * component(A, I) * component(A, J) % p))
        for t, s, ext in pairs:
            T, S = [[linear(x, u, ext) for u in A] for x in (t, s)]
            a, b = (1, 1) if ext else (int(t in A), int(s in A))
            values = [mul[x][y] for x, y in zip(T, S)]
            require(max(values) < p, ("rational", p, t, s))
            v = abs(sum((pow(x, d, p) + 1) % p - 1 for x in values))
            vertices = polygon(v, a, b)
            width, height = vertices[-1][0], vertices[0][1]
            left = [polynomial(x, y, width) for x, y in zip(T, S)]
            right = [polynomial(y, x, height) for x, y in zip(T, S)]
            # Laplace expansion. Each minor is a Vandermonde times h shifted powers.
            # The common nonzero binomial and bracket factors are independent of I.
            coeff = [[0] * (height + 1) for _ in range(width + 1)]
            for I, J, scalar in partitions:
                f, g = block(left, I, width), block(right, J, height)
                for i, x in enumerate(f):
                    for j, y in enumerate(g):
                        coeff[i][j] = plus[coeff[i][j]][mul[scalar][mul[x][y]]]
            for i, row in enumerate(coeff):
                for j, x in enumerate(row):
                    if x:
                        require(any(k <= i and l <= j for k, l in vertices), (p, A, t, s, i, j))
            if v >= a + b:
                require(all(coeff[i][j] for i, j in vertices), ("vertex", p, A, t, s))
            elif not coeff[0][0]:
                balanced_zeros += 1
            checked += 1
    return checked, balanced_zeros


def main():
    area = sum(total_tests(p) for p in (5, 7, 11))
    checked = zeros = 0
    for p in (5, 7, 11, 13, 17):
        samples = [(0, p), (1, 2)]
        if p >= 7:
            samples.extend([(0, 1, p-1, p), (0, 1, 2, 4)])
        if p >= 11:
            samples.extend([(0, 1, 3, 4, 6, p), (0, 1, 2, 3, 4, 5, 6, p)])
        a, b = contact_tests(p, samples)
        checked += a
        zeros += b
    require(zeros > 0, "balanced exceptions missed")
    print(f"Checked {area} projective area pairs, {checked} jet expansions, "
          f"including {zeros} additional zeros at balanced forms.")


if __name__ == "__main__":
    main()
