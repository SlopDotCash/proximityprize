#!/usr/bin/env python3
"""Degree and interpolation checks for shifted-marked-list.md."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from itertools import permutations
from math import comb
from pathlib import Path
from runpy import run_path

from probe_shifted_pair_rank import check, P1

older = run_path(str(Path(__file__).with_name("shifted-pair-extraction.py")))
add, mul, divrem, value = (older[k] for k in ("add", "mul", "divrem", "value"))


def bounds():
    h, r = 2**28, 26000
    check(P1 > 100*(4*h)**2, "characteristic")
    A = 10000000
    k = 8
    weight = 4*k-1
    powers = [(i, j) for i in range(weight//3+1) for j in range(4)
              if 3*i+4*j <= weight]
    top = max(i+2*j for i, j in powers)
    total = max(i+j for i, j in powers)
    q = 4*r+6
    D = q*top+12*total
    unknowns = len(powers)*(A+1)
    conditions = 4*k*(A+D+1)
    check(unknowns > conditions, "first interpolation")
    cost = q*top+3*weight
    cross = 4*(2*q+9)
    zeros = k*(4*h+6-cost)-2*comb(k, 2)*cross
    height = weight*(h+1)+A
    check(zeros > height, "initial relation")
    print("charts, powers, top, total", k, len(powers), top, total)
    print("interpolation surplus", unknowns-conditions, "roots", zeros, "degree", height)
    jets = [(i, j) for i in range(5) for j in range(9) if 3*i+4*j <= 32]
    check(len(jets) == 36, "jet monomial count")
    for b0 in range(1, 4):
        unknowns = len(jets)*(23*A+1)+11*(9-b0)*(22*A+1)
        check(unknowns > 99*(23*A+1), "jet dimension")
        check(3*h*11 > 32*(h+1)+23*A, "jet forcing")
        check((23*b0+8)*A < 3*h, "elimination")
    print("jet monomials", len(jets), "largest resultant height", 77*A, "graph height", 3*h)
    sites = (h+1-5-2*6-2*21)//2
    branch = 2*(A+10*q+21)+3*21
    check((sites-210000)//2 > branch, "critical coverage")
    weights = {}
    for i in range(5):
        for j in range(4):
            weights.setdefault(3*i+4*j, []).append((i, j))
    check([w for w in weights if len(weights[w]) > 1] == [12], "top weight")
    # The two reductions have leading monomials Z² and T⁴, leaving
    # T³Z (the top derivative term) among the standard monomials.
    standard = {(i, j) for i in range(4) for j in range(2)}
    check(len(standard) == k and (3, 1) in standard, "critical algebra")
    check(4*6499+3 <= r, "rotation thresholds")
    # Values of the critical branches according to vanishing line count.
    one_zero = {-2, 0, 2}
    private = {4, 6}
    check(not private.intersection({3+v for v in one_zero} | {2-1}), "marked errors")
    outside = {j+v for j in range(-2, 2) for v in (-2, -1, 0, 2)} | {3-2}
    check(not private.intersection(outside), "other sites")
    print("critical sites", sites, "per-branch resultant bound", branch)


def four_rotations():
    h, r, s = 2**28, 64, 4
    q, A = 4*r+6, 150000
    powers = [(i, j) for i in range(11) for j in range(7) if 3*i+4*j <= 31]
    jets = [(a, b) for a in range(2) for b in range(4) if 2*a+b < 4]
    check(len(powers) == 49 and len(jets) == 6, "four-chart counts")
    charge = 0
    for a, b in jets:
        support = [(i-a, j-b) for i, j in powers if i >= a and j >= b]
        ell = max(i+2*j for i, j in support)
        total = max(i+j for i, j in support)
        check(ell <= 14-a-2*b and total <= 10-a-b, "charge")
        charge += q*(14-a-2*b)+12*(10-a-b)
    margin = len(powers)*(A+1)-2*s*(len(jets)*(A+1)+charge)
    check(margin > 0, "multiplicity-four interpolation")
    print("four rotations, interpolation surplus", margin)
    # All graph-vanishing tests use at most four contacts per chart.
    losses = s*(14*q+3*31)+4*comb(s, 2)*(8*q+36)
    check(losses+A+31 < h, "all contact counts")
    check(12*A < 3*h, "uniqueness of a small graph relation")

    def count(w):
        return sum((w-4*j)//3+1 for j in range(w//4+1))

    W = 432
    margins = []
    for x, y, bound in [(4, 3, 6), (3, 4, 8)]:
        for m in range(1, bound+1):
            terms = count(W)-count(W-x*m-1)
            D = W*(h+1)//(terms-1)
            check(terms*(D+1) > W*(h+1)+D+1, "graph dimension")
            margins.append(y*h-m*D-W//x*A)
    check(min(margins) > 0, "weighted sharpness")
    print("contact loss", losses, "graph dimension cases", len(margins),
          "least elimination margin", min(margins))
    pairs = [(a, b) for a in range(1, 11) for b in range(1, 7) if 3*a == 4*b]
    check(pairs == [(4, 3), (8, 6)], "balanced degrees")
    check(4*3 > 8, "singular points exceed cubic discriminant")
    check(4*2*3 > 24-4 and 4*(2*2+1) > 31-12, "derivative and cofactor")
    check((31-24)//3 < 4, "four distinct roots")
    for m in range(1, 65):
        for k in (1, 2):
            for total in range(m, 3*m+1):
                if not (total+k) % 4:
                    # Maximum possible misses of the heaviest (total+k)/4 orbits.
                    missing = ((total+k)*(4*m-total))//(4*m)
                    check(missing <= m+1, "rounding")


def antipodes():
    """No projective image of five sixth roots in the grid includes two antipodal pairs."""
    # Work in Z[z] for z²=z−1, then reduce the resulting rational ratios modulo P1.
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

    def diff(x, y):
        return x[0]-y[0], x[1]-y[1]

    def prod(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c+b*d

    p, n = P1, 2**30
    ratios = set()
    for a, b, c, d in permutations(roots, 4):
        x, y = prod(diff(a, c), diff(b, d))
        u, v = prod(diff(a, d), diff(b, c))
        check(x*v == y*u, "constant cross-ratio")
        f, g = (x, u) if u else (y, v)
        ratios.add(f*pow(g, -1, p) % p)
    check(len(ratios) == 15, "sixth roots")
    feasible = set()
    for r in ratios:
        t = 2*(1+r)*pow(1-r, -1, p) % p
        for _ in range(30):
            t = (t*t-2) % p
        if t == 2:
            feasible.add(r)
    check(feasible == {p-1}, "fourth roots only")
    i = next(root for a in range(2, 1000)
             if (root := pow(a, (p-1)//4, p))**2 % p == p-1)
    for s in (i, p-i):
        fifth = set()
        for r in ratios:
            f = (1+s)*r-(1-s)
            g = (1+s)*r+(1-s)
            if g % p:
                y = f*pow(g, -1, p) % p
                if pow(y, n, p) == 1:
                    fifth.add(y)
        check(fifth == {p-s}, "no further overlap")
    print("sixth-root ratios", len(ratios), "possible antipodes ±1,±i, no fifth site")


def fixture():
    # The F_17 complete marking. Check the two shared rational-map heights
    # and polynomial C = F_B on all choices of the initial error locator.
    p = 17
    lines = [[], [13, 1], [16, 9], [6, 15]]
    base = [3, 15, 8, 12, 6, 1]
    B = [7, 3, 0, 12, 3]
    locs = [add(p, base, mul(p, t, B)) for t in lines]
    for i, A in enumerate(locs):
        rest = [j for j in range(4) if j != i]
        F = [1]
        for j in rest:
            F = mul(p, F, locs[j])
        crit = []
        for j in rest:
            f, rem = divrem(p, F, locs[j])
            check(not rem, "product")
            crit = add(p, crit, mul(p, f, add(p, lines[j], lines[i], -1)))
        values = [x for x in range(1, p) if value(p, A, x)*value(p, F, x) % p == 0]
        check(len(values) == 14, "support of the divisor of t")
        degree = 0
        for x in range(1, p):
            hits = [j for j in range(4) if not value(p, locs[j], x)]
            if i in hits:
                degree += 4-len(hits)
                if len(hits) == 1:
                    check(value(p, crit, x), "private pole")
            elif len(hits) == 1:
                check(value(p, crit, x), "private zero")
            elif len(hits) == 2:
                check(not value(p, crit, x), "colliding targets")
        check(degree == 12, "degree with the marked numerator")
        check(3*(len(A)-1) == 15 and 4*(len(A)-1) == 20, "universal chart heights")
    print("F_17, four rebased charts, universal heights (15, 20)")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    bounds()
    four_rotations()
    antipodes()
    fixture()
