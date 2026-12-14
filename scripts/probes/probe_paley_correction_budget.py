#!/usr/bin/env python3
"""Exact checks of grid amplification and private prime accounting."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from probe_paley_shift_multiplicities import require


def factor(n):
    require(n > 0, "positive integer")
    factors = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] += 1
            n //= p
        p += 1
    if n > 1:
        factors[n] += 1
    return factors


def kernel(n):
    return prod(p for p, v in factor(n).items() if v % 2)


def supports(h):
    law = Counter()
    for xs in product(range(8), repeat=h):
        law[tuple(i for i, c in sorted(Counter(xs).items()) if c % 2)] += 1
    return law


def grids(h, offset, generators, expected=None):
    law = supports(h)
    entries = list(law)
    allowed = {kernel(a*prod(s)) for a in range(1, 6)
               for d in range(len(generators)+1) for s in combinations(generators, d)}
    classes = {(r, s): kernel(prod(offset+j-i for i in r for j in s))
               for r in entries for s in entries}
    nbr = {r: {s for s in entries if classes[r, s] in allowed} for r in entries}
    count = sum(law[r]*sum(law[s] for s in nbr[r]) for r in entries)
    joint = sum(law[r]*law[t]*sum(law[s] for s in nbr[r] & nbr[t])**2
                for r, t in product(entries, repeat=2))
    one, four = Q(count, 8**(2*h)), Q(joint, 8**(4*h))
    require(four >= one**4, "Jensen with replacement")
    if expected is not None:
        require(four == expected, "four-test mass")
    disjoint = [(s, t) for s, t in product(entries, repeat=2)
                if len(s) == len(t) == h and not set(s).intersection(t)]
    success = 0
    for (r, t), (s, u) in product(disjoint, repeat=2):
        cells = [classes[x, y] for x, y in product((r, t), (s, u))]
        success += int(all(g in allowed for g in cells))
        full = prod(offset+j-i for i in r+t for j in s+u)
        require(kernel(prod(cells)) == kernel(full), "amplification identity")
    if h == 4 and offset == 8:
        require(success == 0 and four > 0, "distinctness before Jensen fails")
    return len(disjoint)**2, success


def private():
    tested = 0
    for labels in combinations(range(13), 6):
        factors = {(a, b): factor(b-a) for a, b in combinations(labels, 2)}
        for a, b in product(labels[:3], labels[3:]):
            other = {p for (x, y), f in factors.items() if b not in (x, y) for p in f}
            private_part = {p: v for p, v in factors[a, b].items() if p not in other}
            for p in private_part:
                require(sum(p in f for f in factors.values()) == 1, "private divisor")
            mass = prod(p**v for p, v in private_part.items())
            excess = prod(p**(v-1) for p, v in private_part.items())
            require(mass <= kernel(mass)*excess**2, "repeated cost")
            tested += 1
    return tested


def sharp():
    cases = 0
    for h in (2, 4, 6):
        for rows, cols in product(product((3, 4), repeat=h), product((5, 6), repeat=h)):
            f = prod(y-x for x in rows for y in cols)
            q = kernel(f)
            require(q <= 4**(h*h) and kernel(q*f) == 1, "sharp threshold")
            cases += 1
    return cases


def main():
    runs = [
        grids(2, 8, (2, 3)),
        grids(4, 8, (2, 3), Q(1221784715, 68719476736)),
        grids(4, 9, (2, 3, 7), Q(56182005, 1073741824)),
    ]
    print(f"{runs} (distinct grids, successes), "
          f"{private()} private-part checks, {sharp()} cutoff cases")


if __name__ == "__main__":
    main()
