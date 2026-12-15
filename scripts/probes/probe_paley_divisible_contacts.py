#!/usr/bin/env python3
"""Check Boolean restrictions and an exact prime-field obstruction to the moment test."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def check_cube():
    """All constant-free Boolean quadratics, and all pairs of ternary linear forms."""
    n = 5
    high = [x for x in product(range(2), repeat=n) if sum(x) >= n-2]
    monomials = [x + tuple(a*b for a, b in combinations(x, 2)) for x in high]
    basis = [sum(bit << i for i, bit in enumerate(row)) for row in monomials]
    # Every polynomial should vanish on at least one large support.
    for p in range(1 << len(monomials[0])):
        require(any((p & x).bit_count() % 2 == 0 for x in basis), ("quadratic", p))
    vertices = [x for x in product(range(2), repeat=n) if any(x)]
    zeros = []
    for c in product(range(3), repeat=n):
        zeros.append(sum(1 << i for i, x in enumerate(vertices)
                         if sum(a*b for a, b in zip(c, x)) % 3 == 0))
    for a in zeros:
        for b in zeros:
            require(a & b, ("linear", a, b))
    # Two disjoint pairs of equal basis vectors require all four deletions.
    require(zeros[3**4 + 3**3] & zeros[3**2 + 3] == 1, "sharp loss")
    print(f"Checked {1 << len(monomials[0])} binary quadratics and "
          f"{len(zeros)**2} pairs of ternary linear forms.")


def check_weights():
    """Dynamic programming over the residues of mass and the first two label moments."""
    count = 0
    for p in (7, 11, 13):
        for cap in (p//2, p-1):
            best = {(0, 0, 0): 0}
            for n, b in enumerate(range(p), start=1):
                new = {}
                for (x, y, z), total in best.items():
                    for w in range(cap+1):
                        key = (x+w) % p, (y+b*w) % p, (z+b*b*w) % p
                        new[key] = max(new.get(key, 0), total+w)
                best = new
                require(best[0, 0, 0] >= n*cap - 3*(p-1), ("mass", p, cap, n))
                count += 1
    print(f"Checked {count} maximal masses with three simultaneous restrictions.")


def example():
    p = 151
    A = range(6)
    pairs = [(23, 41), (42, 47), (43, 128), (44, 99), (39, 45), (20, 40)]
    weights = {b: 75+j for pair in pairs for j, b in enumerate(pair)}
    require(len(weights) == 12 and set(A).isdisjoint(weights), "distinct labels")

    def chi(a, b):
        return (pow(b-a, p//2, p) + 1) % p - 1

    for i, pair in enumerate(pairs):
        for b in pair:
            require([a for a in A if chi(a, b) < 0] == [i], ("column", b))
    total = sum(weights.values())
    require(total == 6*p, "total")
    for a in A:
        require(sum(w*chi(a, b) for b, w in weights.items()) == 4*p, ("row", a))
        for c in A:
            gram = sum(w*chi(a, b)*chi(c, b) for b, w in weights.items())
            require(gram == (6 if a == c else 2)*p, ("Gram", a, c))
    for mask in product(range(2), repeat=6):
        moment = 0
        for b, w in weights.items():
            for a in A:
                if mask[a]:
                    w *= chi(a, b)
            moment += w
        require(moment % p == 0, ("moment", mask))
    print("p=151: all 64 sign moments vanish modulo p, relative bias 2/3.")


if __name__ == "__main__":
    check_cube()
    check_weights()
    example()
