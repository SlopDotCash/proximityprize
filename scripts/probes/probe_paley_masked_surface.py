#!/usr/bin/env python3
"""Finite Gram identities for Paley transforms with complex column weights."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product
from math import prod

from probe_paley_shift_multiplicities import require


def energy(terms):
    """Squared modulus for a sum of signed fourth roots, with integer arithmetic."""
    parts = [0]*4
    for exponent, weight in terms:
        parts[exponent % 4] += weight
    return (parts[0]-parts[2])**2+(parts[1]-parts[3])**2


def gram(p, k, mult, cutoff):
    # Characters x -> i^(j*x) on four inputs are orthogonal.
    # Consequently their balanced tensors have eigenvalues mult[j].
    char = [0]+[1 if pow(i, (p-1)//2, p) == 1 else -1 for i in range(1, p)]
    tuples = list(product(range(4), repeat=2*k))
    phase = [sum(x[:k])-sum(x[k:]) for x in tuples]
    signs = [[prod(char[(a-z) % p] for a in x) for x in tuples] for z in range(p)]
    signs.append([1]*len(tuples))
    retained = {j: w for j, w in enumerate(mult) if 0 < w <= cutoff}
    require(0 < len(retained) <= 4, "truncation")
    for i, j in product(range(4), repeat=2):
        value = energy(((i-j)*x, 1) for x in phase)
        require(value == (len(tuples)**2 if i == j else 0), "tensor orthogonality")

    # Both sides are multiplied by the square of the tuple count.
    left = 0
    for (i, a), (j, b) in product(retained.items(), repeat=2):
        for d, e in product(signs, repeat=2):
            left += a*b*energy(((i-j)*x, u*v) for x, u, v in zip(phase, d, e))
    right = 0
    hs = 0
    for i, j in product(range(len(tuples)), repeat=2):
        entry = energy((u*(phase[i]-phase[j]), w) for u, w in retained.items())
        hs += entry
        right += entry*sum(d[i]*d[j] for d in signs)**2
    require(left == right, "two evaluations of squared Gram entries")
    trace2 = sum(w*w for w in retained.values())
    require(hs == len(tuples)**2*trace2, "Hilbert-Schmidt identity")
    require(trace2 <= cutoff*sum(mult), "spectral cutoff")
    print(f"p={p} k={k} cutoff={cutoff} trace2={trace2} Gram numerator={left}")


if __name__ == "__main__":
    for degree in (1, 2):
        for limit in (1, 2, 4):
            gram(11, degree, (4, 3, 2, 1), limit)
