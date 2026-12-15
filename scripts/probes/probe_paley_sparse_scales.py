#!/usr/bin/env python3
"""Count scaled triples and enumerate actual folded lists after sparse sign changes."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product

from probe_paley_folded_list import evaluate, locator
from probe_paley_shift_multiplicities import require


def triples(p):
    # Choose three input labels at infinity, 0 and 1. Their determinants
    # against a finite label z are 1, -z and 1-z.
    units = range(1, p)
    cases = pairs = 0
    for k in range(1, min(4, p)):
        for S in combinations(units, k):
            pts = {(b*pow(a, -1, p) % p, c*pow(a, -1, p) % p)
                   for a, b, c in product(S, repeat=3)}
            used = set()
            for u, v in product(units, repeat=2):
                # Normalize row scales to (1, u, v). Then x = -uz, y = v(1-z).
                a, b = -pow(u, -1, p), pow(v, -1, p)
                on_line = {(x, y) for x, y in pts if (a*x+b*y) % p == 1}
                by_label = {}
                for z in range(p):
                    for w in S:
                        x, y = -u*z % p, v*(1-z) % p
                        if w*x % p in S and w*y % p in S:
                            by_label[z] = (x, y)
                require(set(by_label.values()) == on_line and len(by_label) == len(on_line),
                        ("row scales", p, S, u, v))
                for x, y in combinations(sorted(on_line), 2):
                    require((x, y) not in used, ("unique line", p, S, x, y))
                    used.add((x, y))
            require(2*len(used) <= len(pts)*(len(pts)-1) <= k**6, ("pairs", p, S))
            cases += 1
            pairs += 2*len(used)
    print(f"p={p} alphabets={cases} ordered pairs={pairs}")


def folded(p, u, W):
    n, k, c = len(W), 4*u, 12*u
    require((13*n+12)*u < p and 1 <= min(W) <= max(W) <= u, "size")
    changes = {x+y for x in W for y in W if pow(x+y, (p-1)//2, p) != 1}
    require(changes and (2*len(changes))**6 <= p, ("sparsity", changes))

    def psi(z):
        if abs(z) in changes:
            return 1 if z > 0 or p % 4 == 1 else -1
        return 1 if pow(z, (p-1)//2, p) == 1 else -1 if z % p else 0

    require(all(psi(z) == psi(-z)*psi(-1) for z in range(2*u+1)), ("parity", p))
    require(all(psi(x+y) == 1 for x in W for y in W), ("plant", p))
    roots = {z for z in range(1, 2*u+1) if psi(z) == 1}
    roots.update(range(2*u+1, 2*u+1+k-len(roots)))
    grid = sorted(roots | {0} | {c+y for y in W})
    answers = {x: set() for x in W}
    for T in combinations(grid, k+1):
        x = (sum(roots)+c-sum(T)) % p
        if x not in answers:
            continue
        received = [0]*k+[(x-c-sum(roots)) % p, 1]
        f = [(a-b) % p for a, b in zip(received, locator(T, p))]
        require(f[k:] == [0, 0], ("degree", p, T))
        hits = tuple(z for z in grid if evaluate(f, z, p) == evaluate(received, z, p))
        require(hits == T, ("support", p, T))
        answers[x].add(tuple(f))
    require(all(len(lst) == n for lst in answers.values()), ("maximum", p, W))
    print(f"p={p} changed={2*len(changes)} grid={len(grid)} dimension={k} "
          f"lists={n} messages per list={n}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        triples(prime)
    folded(998244353, 5, (1, 2, 3, 4, 5))
    folded(2147483647, 8, (1, 2, 4, 8))
