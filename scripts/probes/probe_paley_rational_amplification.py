#!/usr/bin/env python3
"""Exact small-field tests for rational amplification and translated arrays."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product
from math import isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def symbols(p):
    return [0] + [1 if pow(i, (p-1)//2, p) == 1 else -1 for i in range(1, p)]


def fourth(matrix):
    return sum(sum(x*y for x, y in zip(r, s))**2 for r in matrix for s in matrix)


def adaptive(matrix):
    """Pick bounded weights after seeing the signs, then check the trace inequality."""
    def sign(x):
        return (x > 0) - (x < 0)

    v = [1] * len(matrix[0])
    for _ in range(3):
        u = [sign(sum(x*y for x, y in zip(r, v))) for r in matrix]
        v = [sign(sum(x*y for x, y in zip(c, u))) for c in zip(*matrix)]
    score = sum(a*b*x for a, r in zip(u, matrix) for b, x in zip(v, r))
    check(score**4 <= sum(a*a for a in u)**2 * sum(b*b for b in v)**2 * fourth(matrix),
          "adaptive trace bound")
    return score**4


def latin(p, chi):
    # Two different Latin arrays, including a nonlinear relabeling.
    size = 9
    rows = range(size)
    cols = range(2, size+4)
    for power in (1, p-2):
        total = 0
        trace = 0
        for t in range(p):
            matrix = [[chi[(x-y) % p] * chi[(t-pow(x+3*y, power, p)) % p]
                       for y in cols] for x in rows]
            total += adaptive(matrix)
            trace += fourth(matrix)
        m, n = len(rows), len(cols)
        residual = max(0, trace - m*p*n*n - 2*p*m*m*n)
        check(residual**2 <= 196*p*(m*n)**4, "translated fourth trace")
        check(total <= (m*n)**2 * trace, "adaptive fourth moment")


def inversion(p, chi):
    a = [0, 1, 4, 7, 11]
    b = [2, 5, 8, 12, 15]
    c = [3, 6, 9, 13, 16]
    binary = [[chi[(x-y) % p] for y in b] for x in a]
    exceptions = []
    for d, u, v in product((0, 1), (1, 2), (-2, -1, 1)):
        numerators = set()
        for t in range(p):
            # Coefficients of t^2, t, 1 are tested by full evaluation.
            numerators.add((d*(a[0]-t)*(b[0]-t)+u*(b[0]-t)+v*(a[0]-t)) % p)
        if len(numerators) == 1:
            exceptions.append((d, u, v))
    check(exceptions == [(0, 1, -1), (0, 2, -2)], "two-term exception")
    traces = []
    for t in range(p):
        if t in a+b+c:
            continue
        inv = {x: pow(x-t, -1, p) for x in a+b+c}
        diff = [[chi[(inv[x]-inv[y]) % p] for y in b] for x in a]
        check(fourth(diff) == fourth(binary), "original signed trace")
        ternary = [[chi[(x-z) % p] * chi[(inv[x]+inv[y]-inv[z]) % p]
                    for z in c] for x, y in product(a, b)]
        adaptive(ternary)
        traces.append(fourth(ternary))
    check(len(set(traces)) > 1, "moving three-term trace")
    print(f"p={p}: difference trace {fourth(binary)}, "
          f"masked three-term trace range {min(traces)}..{max(traces)}")


def equivariance(p, chi):
    def fourth_site(a, b, c):
        # Homogeneous lift of the fourth point at cross-ratio two.
        return ((b*(c-a)-2*a*(c-b)) % p, (c-a-2*(c-b)) % p)

    def bracket(x, y):
        return (x[0]*y[1] - x[1]*y[0]) % p

    triples = [(i, i+1, i+3) for i in range(6)] + [(0, 2, 4), (3, 1, 9)]
    before = [fourth_site(*tr) for tr in triples]
    fixed = fourth([[chi[bracket(x, y)] for y in before] for x in before])
    for t in range(14, p):
        after = [fourth_site(*(pow(x-t, -1, p) for x in tr)) for tr in triples]
        for (x, y), u in zip(before, after):
            check(u != (0, 0) and bracket((y, x-t*y), u) == 0, "equivariance")
        check(fourth([[chi[bracket(x, y)] for y in after] for x in after]) == fixed,
              "equivariant fourth trace")


def trace_power(matrix, k):
    gram = [[sum(a*b for a, b in zip(x, z)) for z in matrix] for x in matrix]
    result = gram
    for _ in range(k-1):
        result = [[sum(a*b for a, b in zip(row, col)) for col in gram] for row in result]
    return sum(row[i] for i, row in enumerate(result))


def walks(p, chi):
    # h(x) = x^2. The root multiset for each walk consists of the edge sums.
    from collections import Counter

    a, b = range(7), range(7, 14)
    k = 3
    paired = 0
    classes = Counter()
    for row in product(a, repeat=k):
        for col in product(b, repeat=k):
            roots = tuple(sorted(x+y for i, y in enumerate(col)
                                 for x in (row[i], row[(i+1) % k])))
            classes[roots] += 1
            if roots[::2] == roots[1::2]:
                paired += 1
    check(paired <= 15*len(a)**4, "pairing budget for six steps")
    for roots in classes:
        values = [1] * p
        for root in roots:
            values = [v * chi[(t-root) % p] for t, v in enumerate(values)]
        if roots[::2] == roots[1::2]:
            check(sum(values) == p-len(set(roots)), "even root multiplicities")
        else:
            check(sum(values)**2 <= 25*p, "unpaired character sum")
    traces = 0
    for t in range(p):
        matrix = [[chi[((x*x-t*x)-(y*y-t*y)) % p] for y in b] for x in a]
        factor = [[chi[(y-x) % p] * chi[(t-x-y) % p] for y in b] for x in a]
        check(matrix == factor, "quadratic specialization")
        traces += trace_power(matrix, k)
    total = (len(a)*len(b))**k
    check(max(0, traces-p*paired)**2 <= 25*p*(total-paired)**2,
          "sixth moment, including static signs")
    print(f"p={p}: paired walks {paired}/{total}, summed sixth trace {traces}")


if __name__ == "__main__":
    for prime in (43, 97, 193, 257):
        check(all(prime % k for k in range(2, isqrt(prime)+1)), "prime")
        table = symbols(prime)
        latin(prime, table)
        inversion(prime, table)
        equivariance(prime, table)
        if prime == 43:
            walks(prime, table)
