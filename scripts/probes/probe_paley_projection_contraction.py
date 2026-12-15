#!/usr/bin/env python3
"""Small rank calculations for projected sources with dependent normals."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def eliminate(values):
    rows = {}
    for v in values:
        while v:
            pivot = v.bit_length()-1
            if pivot not in rows:
                rows[pivot] = v
                break
            v ^= rows[pivot]
    return len(rows)


def intersection(forms, p):
    """A flat represented by the reduced equations of its affine span."""
    rows = {}
    for equation in forms:
        vec = list(equation)
        for j, row in sorted(rows.items()):
            vec = [(x-vec[j]*y) % p for x, y in zip(vec, row)]
        pivot = next((j for j, x in enumerate(vec[:-1]) if x), None)
        if pivot is None:
            if vec[-1]:
                return None
            continue
        vec = tuple(x*pow(vec[pivot], -1, p) % p for x in vec)
        for j, row in rows.items():
            rows[j] = tuple((x-row[pivot]*y) % p for x, y in zip(row, vec))
        rows[pivot] = vec
    return tuple(v for _, v in sorted(rows.items()))


def ranks(points, p, offset):
    forms = [(*x, 1, (j-offset(x)) % p) for x in points for j in (0, 1)]
    letters = range(len(forms))
    dimension = len(points[0])+1
    betti, differentials = [], []
    prev = {(): 0}
    flats = {(): 1}
    for q in range(1, dimension+1):
        basis = {}
        for term in combinations(letters, q):
            flat = intersection([forms[i] for i in term], p)
            if flat is not None and len(flat) == q:
                basis[term] = len(basis)
                if flat not in flats:
                    # The characteristic polynomial gives an independent dimension check.
                    flats[flat] = -sum(
                        value for upper, value in flats.items()
                        if len(upper) < q and intersection((*flat, *upper), p) == flat
                    )

        relations = []
        for term in combinations(letters, q+1):
            flat = intersection([forms[i] for i in term], p)
            if flat is not None and len(flat) == q:
                relations.append(sum(1 << basis[sub] for sub in combinations(term, q)
                                     if sub in basis))
        images = [0]*len(prev)
        for term, index in basis.items():
            for sub in combinations(term, q-1):
                images[prev[sub]] |= 1 << index
        rel_rank = eliminate(relations)
        betti.append(len(basis)-rel_rank)
        require(betti[-1] == sum(abs(v) for key, v in flats.items() if len(key) == q),
                "flat dimensions")
        differentials.append(eliminate(relations+images)-rel_rank)
        prev = basis

    cohom = [b-u-v for b, u, v in zip(betti, differentials, differentials[1:]+[0])]
    require(differentials[0] == 1 and min(cohom) >= 0, "complex")
    if all(offset(x) == 0 for x in points):
        require(cohom[0] == 0, "regular differences in degree one")
    print(f"D={dimension} N={len(points)} ranks={betti} cohomology={cohom}")
    return cohom


def collision(p, labels):
    """Check off-diagonal Gram energy with repetitions in the projected measure."""
    counts = Counter(labels)
    char = [0]+[1 if pow(x, (p-1)//2, p) == 1 else -1 for x in range(1, p)]
    energy = sum(sum(char[(x-y) % p]*char[(x-z) % p] for x in labels)**2
                 for y, z in product(range(p), repeat=2) if y != z)
    prob = Fraction(sum(c*c for c in counts.values()), len(labels)**2)
    require(Fraction(energy, p*(p-1)*len(labels)**2) ==
            Fraction(p-2, p)*prob-Fraction(p-3, p*(p-1))*(1-prob), "collision formula")


if __name__ == "__main__":
    for source in [
        [(0, 0), (1, 0), (2, 0), (0, 1)],
        [(0, 0), (1, 0), (0, 1), (1, 1)],
        [(a, 0, 0) for a in range(6)],
        [(a, b, 0) for a, b in product(range(3), range(2))],
        [(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)],
    ]:
        ranks(source, 7, lambda x: 0)
        ranks(source, 7, lambda x: sum(z*z for z in x))
    for prime in (5, 7, 11):
        for labels in [(0,)*4, (0, 1, 1, 3), tuple(range(prime))]:
            collision(prime, labels)
    print("Nine exact projected collision identities")
