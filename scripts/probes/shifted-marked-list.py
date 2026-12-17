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


def four_charts():
    h, r, s = 2**28, 1200, 4
    q, A = 4*r+6, 970000
    powers = [(i, j) for i in range(11) for j in range(8) if 3*i+4*j <= 31]
    jets = [(a, b) for a in range(2) for b in range(4) if 2*a+b < 4]
    check(len(powers) == 51 and len(jets) == 6, "four-chart counts")
    charge = 0
    for a, b in jets:
        support = [(i-a, j-b) for i, j in powers if i >= a and j >= b]
        ell = max(i+2*j for i, j in support)
        total = max(i+j for i, j in support)
        check(ell <= 15-a-2*b and total <= 10-a-b, "charge")
        charge += q*(15-a-2*b)+12*(10-a-b)
    margin = len(powers)*(A+1)-2*s*(len(jets)*(A+1)+charge)
    check(margin > 0, "multiplicity-four interpolation")
    print("four charts, interpolation surplus", margin)
    losses = s*(15*q+3*31)+4*comb(s, 2)*(8*q+36)
    check(losses+A+31 < h, "four-chart contact")

    def count(w):
        return sum(w-2*j+1 for j in range(w//2+1))

    H = A+15*q+30
    margins = []
    for b in range(3, 8):
        c = (5*b-1)//9
        terms = count(59)-count(59-2*b-c-1)
        D = 59*(h+1)//(terms-1)
        check(terms*(D+1) > 59*(h+1)+D+1, "graph dimension")
        margins.append(h+1-b*D-29*H)
        for d in range(4*b, 32):
            check(9*(d-3*b-c) > 2*d-4*b, "discriminant contradiction")
    check(min(margins) > 0, "balanced degree bound")
    print("contact loss", losses, "height", H, "least elimination margin", min(margins))
    for m in range(1, r+1):
        for k in (1, 2):
            # Complete the square in (S+k)(4M-S)/(4M).
            check((4*m+k)**2 < 16*m*(m+2), "rounding")


def three_charts():
    """Check the three-chart interpolation, pole losses, and elimination."""
    h, r, A = 2**28, 24, 62000
    q0, q = 4*r+6, 8*r+12
    powers = [(i, j) for i in range(24) for j in range(11) if i+2*j <= 23]
    jets = [(a, b) for a in range(3) for b in range(6-2*a)]
    check((len(powers), len(jets)) == (154, 12), "three-chart counts")
    charge = 0
    for a, b in jets:
        m = 10-b
        k = 23-a-2*b+2*m
        check(max(i-a+2*(j-b)+2*m for i, j in powers if i >= a and j >= b) <= k,
              "weight after differentiation")
        charge += (m+k//3)*q+3*m+3*(2*k-3)
    surplus = 154*(A+1)-12*(12*(A+1)+charge)
    check(surplus > 0, "triple interpolation")
    cross = 8*q0+36
    loss = 2*(A+53*(q+3)+18*43+6+43*(2*r+4)+20*3
              +43*(q+3)+18*43+10*q+10*cross)+6*cross
    check(24*h-loss > 23*(h+1)+A, "triple contact")
    print("three charts, interpolation surplus", surplus, "contact loss", loss)

    def count(w):
        return sum(w-2*j+1 for j in range(w//2+1))

    W = 368
    margins = []
    for b in range(1, 11):
        M = count(W-2*b-1)
        n = count(W)-M-1
        check(W*(h+1) >= (n+M)*A, "degree availability")
        for a in (0, A):
            margins.append(n*(h+1)-b*(W*(h+1)-M*a)-n*(W//2)*a)
    check(min(margins) > 0, "integral velocity")
    size = 43*q0+3*(A+20*q0+30)
    check(60*size < 3*h and 30*27 < P1, "common relation")
    check(32*(2*q0+9) < P1 and P1 % 3 == 2, "small ratios and cube roots")
    print("velocity endpoint margin", min(margins), "resultant bound", size)
    # Coefficients depending on one Y_i vanish at two distinct roots.
    # Test the elimination order for all possible mixed exponents.
    active = {(i, j, k) for i in range(3) for j in range(3) for k in range(3)
              if i+j+k <= 4}
    for total in (4, 3, 2):
        for pos in range(3):
            for key in sorted(list(active)):
                rest = sum(key)-key[pos]
                if rest != total:
                    continue
                group = {x for x in active if x[:pos]+x[pos+1:] == key[:pos]+key[pos+1:]}
                if not group:
                    continue
                check(max(3*((4-sum(x))//3)+x[pos] for x in group) <= 1, "two roots")
                active.difference_update(group)
    check(all(sum(key) <= 1 for key in active), "only separate linear terms")
    from math import factorial
    bound = 2*max(factorial(8), 6*factorial(6), 4*factorial(5))
    check(bound == 80640 and bound//6 == 13440, "partition count")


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
    four_charts()
    three_charts()
    antipodes()
    fixture()
