#!/usr/bin/env python3
"""Rank losses and compression for low-degree locator series.

The integer comparisons apply to the half-rate BLS predecessor. Small
controls check basis-product ranks and partial-set counts independently.
The universal linear algebra and geometry are proved in locator-fibres.md.
"""

import argparse
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def triangular(k):
    return k*(k+1)//2


def packing(n, d):
    return Fraction(comb(n, d-1), d) if d else Fraction(1)


def core(n, d):
    # Every (d-1)-shadow of a genuine d-set has at least two dependent draws.
    genuine = Fraction(3*comb(n-3, d-3)+comb(n-3, d-4), d)
    # Pad the sets with slack in all possible ways. Count faces of a single
    # (d-1)-set with all one-element extensions, once per distinct face.
    slack = Fraction(comb(n, d-1), 1+(d-1)*(n-d+1))
    return genuine + slack


def max_loss(r):
    """Maximize the graph loss over all admissible threshold rank profiles."""
    @cache
    def solve(level, upper, remaining):
        if not remaining or level > r-2:
            return 0
        best = 0
        for q in range(1, min(upper, remaining)+1):
            edges = triangular(min(q, r-2))+triangular(max(q-r+2, 0))
            best = max(best, level*edges + solve(level+1, q, remaining-q))
        return best
    return solve(1, r, r)


def production():
    D, A = 2**29-1, 549453955
    e, gap = 2**30-A, A-D
    B = 154095187621958656428822154526901524485
    rows = []
    for r in range(61, 73):
        s = 133-r
        d = s+3
        check(e//s < gap and 2*(e//s) < A, r)
        plane = Fraction(comb(r+s+3, r), r+1)
        loss = max_loss(r)
        check(loss == triangular(r-2)+6, r, loss)
        free = comb(r+2, 2) - loss
        check(free > 0, r, loss)
        ordinary = Fraction(comb(r+d+2, r), free)
        whole = core(r+1+d, d)
        hyperplane = core(r+d, d)+max(packing(r+d, j) for j in range(d))
        # Also check the independent rational-pencil exclusion at expansion two.
        check(e//(s//2) < 2*gap and A//gap == 43, r)
        pencil = Fraction(comb(r+s+2, r), r+1-A//gap)
        row = (plane, ordinary, whole, hyperplane, pencil)
        check(all(x < B for x in row), r, row)
        rows.append(row)
        print("split", (r, s), "loss", loss, "dimension", free,
              "floors", *(int(x) for x in row))
    maxima = [int(max(col)) for col in zip(*rows, strict=True)]
    check(maxima == [
        86218923998960285726185640663701108500,
        117608584208105567239485261355550732850,
        87818931129187525249051528368026436783,
        130614679134857349608761014337345257666,
        120347248081882065492800790093082797281,
    ], maxima)
    print("maxima", *maxima)
    print("reserves", *(B-x for x in maxima))
    return maxima


def rank(vectors, p):
    pivots = {}
    for v in vectors:
        x = [z % p for z in v]
        for j in range(len(x)):
            z = x[j]
            if z == 0:
                continue
            if j not in pivots:
                t = pow(z, -1, p)
                pivots[j] = [u*t % p for u in x]
                break
            x = [(u-z*w) % p for u, w in zip(x, pivots[j], strict=True)]
    return len(pivots)


def poly(labels, degree, p):
    """Coefficient vector of product of evaluation functionals."""
    terms = {(0,)*(degree+1): 1}
    for a in labels:
        nxt = Counter()
        for expo, value in terms.items():
            for i in range(degree+1):
                key = tuple(x+int(j == i) for j, x in enumerate(expo))
                nxt[key] += value*pow(a, i, p)
        terms = {expo: value % p for expo, value in nxt.items()}
    return [terms[key] for key in sorted(terms)]


def basis_case(vectors, labels, p=101):
    indices = range(len(labels))
    groups = sorted(set(labels))
    r = rank(vectors, p)

    def loss(removed):
        return r-rank([v for a, v in zip(labels, vectors, strict=True)
                       if a not in removed], p)

    singles = sum(loss([x]) for x in groups)
    bases = {tuple(sorted(labels[i] for i in I)) for I in combinations(indices, r)
             if rank([vectors[i] for i in I], p) == r}
    binary = rank([poly(B, 1, p) for B in bases], p)
    check(binary >= r+1-singles, r, binary, singles)
    if singles:
        return 0, 0
    weights = [(loss((a,b)), a, b) for a, b in combinations(groups, 2)]
    total = sum(triangular(w) for w, _, _ in weights)
    ternary = rank([poly(B, 2, p) for B in bases], p)
    check(ternary+total >= comb(r+2, 2), r, ternary, total)
    roots = {i: i for i in groups}
    forest = 0
    for w, a, b in sorted(weights, reverse=True):
        if roots[a] != roots[b]:
            forest += w
            roots = {i: roots[a] if j == roots[b] else j for i, j in roots.items()}
    check(forest <= r, forest, r)
    return 1, int(ternary+total == comb(r+2, 2))


def basis_controls():
    rng = Random(19815)
    total = eligible = sharp = 0
    for r in range(1, 6):
        # A repeated pair has drop r, testing the triangular multiplicity.
        unit = [[int(i == j) for j in range(r)] for i in range(r)]
        for case in range(42):
            if case == 0:
                vectors, labels = unit*2, [3]*r+[7]*r
            elif case == 1:
                vectors, labels = unit+[[1]*r], list(range(r+1))
            else:
                n = r+rng.randrange(1, 5)
                vectors = [[rng.randrange(3) for _ in range(r)] for _ in range(n)]
                labels = [rng.randrange(1, 2+n) for _ in range(n)]
            app, exact = basis_case(vectors, labels)
            eligible += app
            sharp += exact
            total += 1
    check(sharp >= 10, sharp)
    print("binary, eligible ternary, sharp ternary checks", total, eligible, sharp)


def compression_controls():
    rng = Random(742)
    trials = sharp = faces = 0
    for n, d in ((7, 4), (9, 6), (11, 7)):
        points = list(range(n))
        p = 101
        for case in range(18):
            if case == 0:
                # Common factor of degree three makes the draw bound sharp.
                matrix = [[(x*(x-1)*(x-2)*pow(x, j, p)) % p for j in range(d-2)]
                          for x in points]
            else:
                while True:
                    forms = [[rng.randrange(p) for _ in range(d+1)] for _ in range(d-2)]
                    if rank(forms, p) == d-2:
                        break
                matrix = [[sum(c*pow(x, j, p) for j, c in enumerate(polyrow)) % p
                           for polyrow in forms] for x in points]
            exceptional = sum(rank([matrix[i] for i in I], p) < d-2
                              for I in combinations(points, d-1))
            limit = 3*comb(n-3, d-3)+comb(n-3, d-4)
            check(exceptional <= limit, n, d, case, exceptional, limit)
            trials += 1
            sharp += int(exceptional == limit)
        for size in range(d):
            shadow = {face for extension in combinations(points, d)
                      if set(range(size)).issubset(extension)
                      for face in combinations(extension, d-1)}
            check(len(shadow) >= 1+(d-1)*(n-d+1), n, d, size)
            faces += 1
    check(sharp >= 3, sharp)
    print("hypergeometric trials, sharp examples, padding checks", trials, sharp, faces)


def fibre_controls():
    p = 3
    count = 0
    for size in (3, 4, 5, 6):
        gap = size//2+1
        for t in product(range(p), repeat=size):
            # Every plane with a full-support member normalizes to (1,t).
            zeros = [{i for i, u in enumerate(t) if (a+b*u) % p == 0}
                     for a, b in product(range(p), repeat=2)]
            large = [z for z in zeros if len(z) >= gap]
            check(set.intersection(*large), t)
            count += 1
    print("common-zero tests on fibres", count)


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    basis_controls()
    compression_controls()
    fibre_controls()
    print("PASS for finite comparisons and controls. The general proof is written.")


if __name__ == "__main__":
    main()
