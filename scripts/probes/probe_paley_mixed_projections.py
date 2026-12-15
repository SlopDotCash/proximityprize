#!/usr/bin/env python3
"""Exact checks of mixed replacements and split and nonsplit Gram moments."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product
from math import prod

from probe_paley_shift_multiplicities import require


def replacements():
    checked = 0
    for size in range(3, 10):
        for word in product(range(3), repeat=size):
            for first, second in combinations(range(3), 2):
                require(any(all(len(set(word[:i]+word[i+1:]+(fresh,))) > 1
                                for i in range(size))
                            for fresh in (first, second)), "missing color")
                checked += 1
    print(f"{checked} mixed color choices")


def moment(p, d, length, sites):
    """Compare opening rows, pairing columns, and centering each polynomial."""
    char = [0]+[1 if pow(i, (p-1)//2, p) == 1 else -1 for i in range(1, p)]
    # Monic squarefree quadratics, classified by splitting.
    polynomials = {(a, b) for a, b in product(range(p), repeat=2) if (a*a-4*b) % p}
    centered = {((2*c) % p, (c*c-u) % p) for c in range(p) for u in range(1, p)}
    require(centered == polynomials, "centering")
    counts = Counter()
    split = Counter()
    for v in product(range(p), repeat=d):
        images = [(x**(d+1)+sum(c*x**j for j, c in enumerate(v, 1))) % p for x in sites]
        for a, b in polynomials:
            word = tuple(char[(y*y+a*y+b) % p] for y in images)
            counts[word] += 1
            if char[(a*a-4*b) % p] == 1:
                split[word] += 1
    m = len(sites)
    first = sum(f*sum(word)**length for word, f in counts.items())
    second = sum(f*g*sum(i*j for i, j in zip(x, y))**length
                 for x, f in counts.items() for y, g in counts.items())
    # Compress tuples by exponents 0, 1 or 2 using ternarity.
    powers = Counter()
    for indices in product(range(m), repeat=length):
        pattern = tuple(0 if i not in indices else 2-indices.count(i) % 2 for i in range(m))
        powers[pattern] += 1

    def complete(pattern):
        return sum(f*prod(x**e for x, e in zip(word, pattern)) for word, f in counts.items())

    values = {key: complete(key) for key in powers}
    require(first == sum(freq*values[key] for key, freq in powers.items()), "single moment")
    require(second == sum(freq*values[key]**2 for key, freq in powers.items()), "double moment")
    require(sum(split.values())*2 == sum(counts.values()) == p**d*p*(p-1), "both orbit types")
    print(f"p={p} d={d} N={length} single={first} mixed={second}")


def exponent_check():
    for dim in range(3, 41):
        for r in range(dim//2+1, 100):
            cost = r-dim//2
            require(dim*cost >= r, "absorb covering term")
    print("Covering cost for 3 <= D <= 40 and D < 2r <= 198")


if __name__ == "__main__":
    replacements()
    exponent_check()
    moment(5, 2, 4, range(5))
    moment(7, 3, 6, range(6))
