#!/usr/bin/env python3
"""Independent finite checks for the Paley lattice and its parity characterization."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product

from probe_paley_signed_square_root import characters
from probe_paley_shift_multiplicities import require


def matrix(p):
    chi = characters(p)
    return [[chi[(t+u) % p] for u in range(p)] + [1] for t in range(p)] + [[1]*p+[0]]


def mul(C, c):
    return tuple(sum(a*b for a, b in zip(row, c)) for row in C)


def square_norm(c):
    return sum(x*x for x in c)


def check(p):
    C = matrix(p)
    for t in range(p+1):
        require(mul(C, C[t]) == tuple(int(i == t)*p for i in range(p+1)), ("Gram", p, t))
    count = 0
    if p <= 7:
        # Enumerate the entire extended half-rate code with the least-residue lift.
        for coeff in product(range(p), repeat=p//2+1):
            f = tuple(sum(a*t**i for i, a in enumerate(coeff)) % p for t in range(p)) + (coeff[-1],)
            b = mul(C, f)
            require(all(x % p == 0 for x in b), ("integrality", p, coeff))
            require(mul(C, [x//p for x in b]) == f, ("inversion", p, coeff))
            count += 1
    tested = 0
    if p <= 11:
        # Every coefficient vector of squared norm at most 5, including non-unit entries.
        def visit(prefix, remaining):
            nonlocal tested
            if len(prefix) == p+1:
                f = mul(C, prefix)
                n = square_norm(prefix)
                require(square_norm(f) == p*n, ("energy", p, prefix))
                defects = {p if i == p else (-i) % p for i, x in enumerate(f) if (x-n) % 2}
                require(defects == {i for i, x in enumerate(prefix) if x % 2}, ("parity", p, prefix))
                require((len(defects) == n) == all(abs(x) <= 1 for x in prefix), ("shell", p))
                tested += 1
                return
            for value in range(-2, 3):
                if value**2 <= remaining:
                    visit(prefix+(value,), remaining-value**2)
        visit((), 5)
    return count, tested


if __name__ == "__main__":
    results = [check(p) for p in (3, 5, 7, 11, 13, 17, 43, 97)]
    print(f"8 Gram matrices, {sum(x for x, _ in results)} full-code lifts, "
          f"{sum(y for _, y in results)} short integer vectors")
