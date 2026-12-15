#!/usr/bin/env python3
"""Exact controls for the finite difference test on determinant products."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod


@cache
def factors(n):
    row = []
    q = 2
    while q*q <= n:
        power = 1
        while n % q == 0:
            n //= q
            power *= q
        if power > 1:
            row.append((q, power))
        q += 1
    if n > 1:
        row.append((n, n))
    return tuple(row)


@cache
def sf(n):
    value = 1
    for q, power in factors(n):
        while power > 1:
            value = value // q if value % q == 0 else value * q
            power //= q
    return value


def subsets(row):
    return [t for r in range(len(row) + 1) for t in combinations(row, r)]


def check(row, twists):
    support = {q for g in twists for q, _ in factors(g)}
    atoms = [(i, q, b) for i, n in enumerate(row) for q, b in factors(n)]
    whole = prod(row)
    primes = Counter(q for _, q, _ in atoms)
    s = [prod(b for q, b in factors(n) if q in support) for n in row]
    radical = min(sf(g*prod(s)) for g in twists)
    # A test list containing the removed factors for every individual twist.
    removed = [[prod(b for q, b in factors(m)
                     if b > q or primes[q] > 1 or g % q == 0) for g in twists] for m in s]
    residual = prod(m // max(r) for m, r in zip(s, removed, strict=True))
    if residual > radical:
        raise ArithmeticError("smooth part charged twice")
    n = whole // prod(s)
    data = [x for x in atoms if x[1] not in support]
    parts = subsets(data)
    val = {t: prod(b for _, _, b in t) for t in parts}
    raw = {t: radical*sf(b)*(n//b) for t, b in val.items()}
    cost = min(sf(g*whole) for g in twists)
    # Both sides change only at these integer thresholds.
    cuts = {0, cost} | set(raw.values())
    for threshold in cuts:
        total = 0
        for u in parts:
            coefficient = sum((-1)**(len(u)-len(t)) for t in subsets(u)
                              if raw[t] <= threshold)
            if coefficient:
                if any(q == b and sum(q == ell for _, ell, _ in u) == 1
                       for _, q, b in u):
                    raise ArithmeticError("singleton survived")
                if residual*(n//val[u]) > threshold:
                    raise ArithmeticError("short edge bound")
            total += coefficient
        if total != int(cost <= threshold):
            raise ArithmeticError("divisor expansion")
    return len(cuts), len(parts)*len(cuts)


def main():
    counts = cases = terms = 0
    for row in product((1, 2, 3, 4, 6, 8, 10, 12, 15, 25, 30, 49, 77), repeat=3):
        for twists in [(1,), (2, 3), (5, 7, 10, 14), (1, 6, 10, 15)]:
            c, t = check(row, twists)
            cases += 1
            counts += c
            terms += t
    print(f"Verified {cases} data sets, {counts} thresholds, {terms} outer coefficients.")


if __name__ == "__main__":
    main()
