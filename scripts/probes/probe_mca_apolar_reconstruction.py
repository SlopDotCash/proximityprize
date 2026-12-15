#!/usr/bin/env python3
"""Recover the rate-half predecessor line from unlabeled supports in the F73 example."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil

from probe_cubic_apolar_witness import E, K, L, N, P, evaluate, require, vanisher
from probe_mca_projected_supports import annihilator, extend, minus, reduce_row, times

DIM = N-K


def coordinates(basis, target):
    """Coordinates of target in an independent list, recovered by a nullspace."""
    transposed = tuple(zip(*basis, target, strict=True))
    (row,) = annihilator(extend((), transposed, P), len(basis)+1, P)
    return times(row[:-1], -pow(row[-1], -1, P), P)


def reconstruct(supports):
    """Input only the sets of roots. Compute projective labels and then both rows."""
    forms = [vanisher(s) for s in supports]
    basis = forms[:-2]
    a = coordinates(basis, forms[-2])
    b = coordinates(basis, forms[-1])
    require(all(a) and all(b), "a projective frame coefficient vanished")
    labels = [(1, x*pow(y, -1, P) % P) for x, y in zip(a, b, strict=True)]
    labels.extend([(0, 1), (1, 0)])
    require(len(set(labels)) == len(labels), "repeated normalized label")
    rows = []
    for (x, y), f in zip(labels, forms, strict=True):
        for i in range(DIM-E):
            j = [0]*i + f + [0]*(DIM-E-1-i)
            rows.append(times(j, x, P) + times(j, y, P))
    (sol,) = annihilator(extend((), rows, P), 2*DIM, P)
    return labels, sol[:DIM], sol[DIM:]


@lru_cache(None)
def space(s):
    return extend((), (tuple(pow(x, j, P) for j in range(DIM)) for x in s), P)


def projection_check(labels, supports, a, b):
    """Anchor at infinity, intersect lifts of other supports projected along b."""
    active = [s for t, s in zip(labels, supports, strict=True) if t[0]]
    line = extend((), [a, b], P)
    require(len(line) == 2, "dependent rows")
    left = set(range(P))
    eq = ()
    remaining = active.copy()
    steps = 0
    while left:
        s = min(remaining, key=lambda r: len(left & r))
        remaining.remove(s)
        left &= s
        steps += 1
        w = space(s)
        require(any(reduce_row(b, w, P)), "projecting vector in a retained support")
        w = extend(w, [b], P)
        eq = extend(eq, annihilator(w, DIM, P), P)
    projected = extend((), annihilator(eq, DIM, P), P)
    require(projected == line, "intersection failed to recover the original line")
    return steps


@lru_cache(None)
def dual(s):
    return tuple(annihilator(space(s), DIM, P))


def pair_intersection(supports):
    """Use only support unions; no parameters, locator polynomials or anchor."""
    equations = ()
    for s, t in combinations(supports, 2):
        equations = extend(equations, dual(s | t), P)
    return extend((), annihilator(equations, DIM, P), P)


def exceptional_checks(supports, original):
    """Check both allowed family sizes, including every single deletion."""
    for i in range(len(supports)+1):
        family = supports[:i] + supports[i+1:]
        require(pair_intersection(family) == original, "pair span intersection")
        # At each support D the admissible contractions lie in the
        # intersection of Vandermonde spans on the other sets minus D.
        defects = []
        for s in family:
            eqs = ()
            for t in family:
                if s != t:
                    sites = tuple(tuple(pow(x, j, P) for j in range(E+2)) for x in t-s)
                    eqs = extend(eqs, annihilator(extend((), sites, P), E+2, P), P)
            defects.append(E+2-len(eqs))
        require(defects.count(1) >= len(family)-1, "more than one exceptional contraction")
    print("Pairwise unions reconstruct the same line before and after each single deletion")


def example():
    core = {pow(5, i+4*j, P) for i in range(3) for j in range(18)}
    domain = sorted(core | set(sorted(set(range(P))-core)[:N-len(core)]))
    supports = []
    for t in range(P):
        f = [pow(t, L-1-j//3, P) if j % 3 == 0 else 0 for j in range(E+1)]
        roots = frozenset(x for x in domain if evaluate(f, x) == 0)
        if len(roots) == E:
            supports.append(roots)
    require(len(supports) == E+3, "bad family size")
    require(set(Counter(x for s in supports for x in s).values()) == {L-1}, "incidences")
    # Discard the generating order and use support sets alone.
    supports.sort(key=lambda s: sorted(s))
    original = extend((), [tuple(int(j == i) for j in range(DIM))
                           for i in (E-1, E+2)], P)
    exceptional_checks(supports, original)
    tests = 0
    steps = Counter()
    for start in range(len(supports)):
        sample = (supports[start:] + supports[:start])[:L+2]
        labels, a, b = reconstruct(sample)
        require(extend((), [a, b], P) == original, "wrong reconstructed line")
        for (x, y), s in zip(labels, sample, strict=True):
            vector = minus(times(a, x, P), -y, b, P)
            require(not any(reduce_row(vector, space(s), P)), "wrong parameter")
        require(all(sum(not any(reduce_row(z, space(s), P))
                        for z in (b, *(minus(a, -j, b, P) for j in range(P)))) == 1
                    for s in supports), "lost or duplicated support")
        tests += 1
        steps[projection_check(labels, sample, a, b)] += 1
    print(f"F{P} recovered original line and all {len(supports)} supports "
          f"from {tests} unlabeled samples of size {L+2}, projected steps {dict(steps)}")


def production():
    n = 2**30
    e = n//4-1
    l = e//3
    require(3*l == e and n == 4*e+4, "parameters")
    for m in (e+2, e+3):
        b = m-1
        left = e
        for _ in range(17):
            left = left*l//b
        require(left <= 1 and b > l+(l+1), "final exceptional set too large")
        sites = n if m == e+2 else 3*m
        pair = ceil(Fraction(e*(m*e-sites), sites*(m-1)))
        dim = e-2-pair
        require(dim == (201326590 if m == e+2 else 178956969), "anchor dimension")
        print(f"n={n} bad={m} l+3={l+3} core after 18 at most {left}, "
              f"overlap at least {pair}, vector space dimension at most {dim}")


if __name__ == "__main__":
    production()
    example()
