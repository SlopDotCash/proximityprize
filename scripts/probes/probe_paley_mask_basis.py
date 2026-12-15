#!/usr/bin/env python3
"""Check common pivots, column bases and a balanced prime-field example."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import prod

from probe_paley_shift_multiplicities import require


class Span:
    def __init__(self, p):
        self.p = p
        self.basis = {}

    def add(self, row):
        p = self.p
        for i, a in enumerate(row):
            if a % p == 0:
                continue
            if i not in self.basis:
                scale = pow(a, -1, p)
                self.basis[i] = [x*scale % p for x in row]
                return True
            old = self.basis[i]
            for j in range(i, len(row)):
                row[j] = (row[j]-a*old[j]) % p
        return False


def masks(rows, k):
    return [s for j in range(k+1) for s in combinations(rows, j)]


def evaluate(table, support, indicator):
    return [prod((1-z[i])//2 if indicator else z[i] for i in support) for z in table]


def simultaneous(p, labels, table, supports, depth):
    def pivots(indicator):
        spans = Span(p)
        lengths = {s: 0 for s in supports}
        data = {s: evaluate(table, s, indicator) for s in supports}
        for j in range(depth):
            for s in supports:
                if spans.add([v*pow(b, j, p) % p for b, v in zip(labels, data[s])]):
                    require(lengths[s] == j, ("prefix", s, j))
                    lengths[s] += 1
        return lengths

    result = pivots(False)
    require(result == pivots(True), "triangular pivot agreement")
    require(sum(result.values()) == len(labels), "column basis")
    return result


def finite():
    signs = tuple(product((-1, 1), repeat=3))
    supports = masks(range(3), 2)
    count = 0
    for table in product(signs, repeat=4):
        simultaneous(5, range(4), table, supports, 4)
        count += 1
    print(f"Checked both scans on {count} sign tables over five elements.")


def example():
    p = 10009
    rows = range(12)
    balanced = range(4, 12)
    labels, data = [], []
    for b in range(12, p):
        z = tuple(1 if pow(b-i, p//2, p) == 1 else -1 for i in rows)
        if sum(z[:4]) == 2 and sum(z[4:]) == 0:
            labels.append(b)
            data.append(z)

    # Select independent pairs on the balanced rows modulo the lower masks.
    depth = 12
    piv = Span(p)
    supports = []
    for s in masks(balanced, 2):
        values = evaluate(data, s, False)
        r = sum(piv.add([v*pow(b, j, p) % p for b, v in zip(labels, values)])
                for j in range(depth))
        if len(s) < 2 or r == depth:
            supports.append(s)
    pairs = [s for s in supports if len(s) == 2]
    require(len(pairs) == 20, ("pair rank", len(pairs)))

    # Keep columns independent on just the selected pair products.
    high = Span(p)
    pool = []
    for i, (b, z) in enumerate(zip(labels, data)):
        col = [pow(b, j, p)*z[s]*z[t] for s, t in pairs for j in range(depth)]
        if high.add(col):
            pool.append(i)
    require(len(pool) == depth*len(pairs), "high column count")

    # Pack three disjoint bases on all masks through order two and exponent zero.
    low = masks(rows, 2)
    vectors = {i: [prod(data[i][j] for j in s) for s in low] for i in pool}
    chosen = []
    for _ in range(3):
        basis = Span(p)
        block = [i for i in pool if i not in chosen and basis.add(vectors[i].copy())]
        require(not any(basis.add(vectors[i].copy()) for i in pool), "low basis")
        chosen.extend(block)
    require(len(chosen) == len(set(chosen)) <= 224, "disjoint bases")
    chosen.extend([i for i in pool if i not in chosen][:224-len(chosen)])
    lengths = simultaneous(p, [labels[i] for i in chosen], [data[i] for i in chosen],
                           supports, depth)
    print(f"p={p}, level size {len(labels)}, high rank {len(pool)}, "
          f"three bases of rank {len(block)}, square size {sum(lengths.values())}.")


if __name__ == "__main__":
    finite()
    example()
