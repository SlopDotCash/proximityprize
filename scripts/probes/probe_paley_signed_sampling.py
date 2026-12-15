#!/usr/bin/env python3
"""Exact two-column probabilities and a negative global variance on m-subsets."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod

from probe_paley_shift_multiplicities import require


def check(p, m, w, r):
    """Affine symmetry reduces all ordered pairs to columns zero and one."""
    require(p > 2 and all(p % d for d in range(2, isqrt(p)+1)), p)
    K = (p-1)//2
    full = (1 << p)-1
    squares = sum(1 << x for x in {j*j % p for j in range(1, p)})

    def classes(y):
        mask = ((squares << y) & full) | (squares >> (p-y))
        return {-1: full ^ mask ^ (1 << y), 0: 1 << y, 1: mask}

    a, b = classes(0), classes(1)
    # Zero entries are single sites. Each can be selected at most once.
    labels = list(product((-1, 1), repeat=2))
    labels.append((0, 1 if a[0] & b[1] else -1))
    labels.append((1, 0))
    cells = [a[i] & b[j] for i, j in labels]
    require(sum(cells) == full and cells[4:] == [1, 2], (p, labels))

    def sizes(mask):
        return tuple((mask & c).bit_count() for c in cells)

    profiles = Counter(sizes(classes(y)[s]) for y in range(p) for s in (-1, 1))
    require(all(sum(v) == K for v in profiles), p)
    ordinary, planted = comb(p, m), 2*p*comb(K, m)
    denom = ordinary*planted
    coeff = Counter({sizes(full): (1-w)*planted})
    for v, count in profiles.items():
        coeff[v] += w*ordinary*count
    choices = {k: [comb(k, j) for j in range(m+1)] for caps in coeff for k in caps}
    total = first = diagonal = cross = count = 0
    least = None
    for e, f in product(range(2), repeat=2):
        for i in range(m-e-f+1):
            for j in range(m-e-f-i+1):
                for k in range(m-e-f-i-j+1):
                    n = (i, j, k, m-e-f-i-j-k, e, f)
                    mass = sum(c*prod(choices[h][z] for h, z in zip(v, n))
                               for v, c in coeff.items())
                    require(mass >= 0, ("histogram", p, n, mass))
                    least = mass if least is None else min(least, mass)
                    x = sum(u*l for (u, _), l in zip(labels, n))**(2*r)
                    y = sum(v*l for (_, v), l in zip(labels, n))**(2*r)
                    total += mass
                    first += mass*x
                    diagonal += mass*x*x
                    cross += mass*x*y
                    count += 1

    require(total == denom and least > 0, ("normalization", total, denom, least))
    mean = Fraction(p*first, denom*m**(2*r))
    second = Fraction(p*(diagonal+(p-1)*cross), denom*m**(4*r))
    var = second-mean**2
    require(var < 0, ("variance", p, var))
    return count, mean, second, var, len(profiles)


if __name__ == "__main__":
    p, m, w, r = 1019, 16, 2, 24
    count, mean, second, var, profiles = check(p, m, w, r)
    require(count == 3281 and -1967 < 1000*var < -1966, ("witness", count, var))
    print(f"p={p} m={m} w={w} r={r} profiles={profiles} histograms={count}")
    print(f"mean={float(mean):.9f} second={float(second):.9f} variance={float(var):.9f}")
