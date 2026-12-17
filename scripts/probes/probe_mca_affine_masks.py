#!/usr/bin/env python3
"""Exact density induction for mca-affine-masks.md. Only Python integers and rationals."""
from fractions import Fraction as F
from functools import cache
from math import comb

from probe_mu64_unit_lattice import require
from probe_padded_deep_mca import BLS

MAX = 130
BUDGET = BLS // 2**128
TARGETS = (F(9, 80), F(3, 20))


@cache
def peak(n):
    return F(comb(n, n//2), 2**n)


@cache
def local(t):
    return F(2, t+1) if t > 1 else F(1)


@cache
def ceiling(balanced):
    return min(F(1, 2) if balanced >= 63 else F(1), local(balanced-92))


@cache
def mass(balanced, density):
    if density > F(1, 2):
        return F(max(0, balanced-1), 2)
    last = max(i for i in range(balanced+1) if local(i) >= density)
    return F(balanced-last, 3)


@cache
def product(a, b, c):
    """Coefficients of (1+z)^a (1+z^2)^b (1+z^3)^c."""
    if c:
        previous, step = product(a, b, c-1), 3
    elif b:
        previous, step = product(a, b-1, 0), 2
    else:
        return tuple(comb(a, j) for j in range(a+1))
    pad = (0,)*step
    return tuple(x+y for x, y in zip(previous+pad, pad+previous))


@cache
def middle(b, m):
    """Central coefficient after disjoint grouping by distinct weights."""
    if 3*m <= b:
        triples, pairs = b//3, 0
    elif 2*m <= b:
        triples, pairs = b-2*m, 3*m-b
    else:
        triples, pairs = 0, b-m
    singles = b-3*triples-2*pairs
    require(min(triples, pairs, singles) >= 0, "partition sizes")
    # The first grouping may leave up to two arbitrary single positions.
    if 3*m > b:
        require(triples+pairs+singles == m, "number of groups")
    coefficients = product(triples+pairs+singles, triples+pairs, triples)
    require(sum(coefficients) == 2**b, "group size")
    return F(max(coefficients), 2**b)


def single(variables, b):
    balanced = variables-b
    cap = ceiling(balanced)
    naive = 2*cap*peak(b)
    if variables < 124:
        return naive
    for target in TARGETS:
        if naive <= target:
            break
        rho = target/2
        # Suppose the full cube density reaches rho.
        m = next((m for m in range(1, b+1) if cap*middle(b, m) >= rho), None)
        if m is None:
            return target
        space = 64-2*mass(balanced, rho/peak(b))
        if space <= 0:
            return target
        h = b if cap*peak(m)/2 < rho else m
        if 2*space < h:
            t = max(0, m-int(3*space/2))
            if t > 1 and 4*peak(b) < (t-1)*rho:
                return target
    return naive


@cache
def two(n):
    """Two independent equations with minimum nonzero support at least 18."""
    options = [4*peak(l)*peak(n-l) for l in range((n+1)//2, n-18+1)]
    options.append(4*peak(2*(n//4))**2)
    return max(options)


def verify():
    for gain in (2451, 2452):
        n, k, a = 2**30, 2**29, 132*2**22+gain
        require(n < 64*(a-k) and n-a < 31*(a-k), "physical constants")
    # Rank-zero fibers have at most one mask.
    bounds = [F(1)]
    for r in range(1, MAX+1):
        cases = [("rank drop", bounds[-1]/2), ("cube", ceiling(r))]
        for a in range(2, min(r, 16)+1):
            cases.append(("short", 2*peak(a+1)*bounds[r-a]))
        if r >= 17:
            cases.append(("balanced", min(2*peak(18), 2*ceiling(r+1))))
        for b in range(18, r+2):
            cases.append(("unbalanced", single(r+1, b)))
        for n in range(19, r+3):
            cases.append(("two", two(n)*bounds[r+2-n]))
        branch, best = max(cases, key=lambda v: v[1])
        bounds.append(min(F(1), best))
        if r >= 125:
            print("Rank", r, "bound", bounds[r], "largest term", branch, flush=True)
    require(bounds[MAX] <= TARGETS[0] and 9*2**MAX < 80*BUDGET, "final margin")


if __name__ == "__main__":
    verify()
