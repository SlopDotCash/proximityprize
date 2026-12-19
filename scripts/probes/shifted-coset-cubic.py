#!/usr/bin/env python3
"""Arithmetic and finite checks for shifted-coset-cubic.md. Python 3.10+."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from runpy import run_path

from probe_shifted_pair_rank import P1, check

earlier = run_path(str(Path(__file__).with_name("shifted-pair-extraction.py")))
add, mul, divrem, value, trim = (earlier[k] for k in ("add", "mul", "divrem", "value", "trim"))
P = 17


def ceiling(a, b):
    return -(-a//b)


def production():
    h = 2**28
    lower = []
    blocks = [(a, i) for a in range(4) for i in range(3)]
    den = [(5+2*a-i)//3 for a, i in blocks]
    common = [ceiling(24-4*a-4*i, 3) for a, i in blocks]
    check(sum(den) == 24 and sum(common) == 60, "Laurent blocks")
    for m in (1 << j for j in range(21)):
        d = h//m
        check(P1 > 16*h and d*m == h, "characteristic")

        def bound(r):
            return 3*((68*r+303)//7)+29*r+84

        target = max(0, (d-214)*7//407)
        while bound(target) < d:
            target += 1
        for r in {0, h, target-1, target}:
            L = 4*r+6
            A = (68*r+303)//7
            unknowns = m*(19*(A+1)-21*r-3*(3*r+3)-2*(r+3))
            sizes = [A+(9-i)*r+19+3*b-r*c
                     for (_, i), b, c in zip(blocks, den, common)]
            check(min(sizes) > 0, "block size")
            equations = m*sum(sizes)
            check(unknowns-equations == m*(7*A-68*r-296) > 0, "strict surplus")
            resultant = 8*L+3*(A+9*r+18)-24*r-6*(r+3)
            check(resultant == bound(r), "resultant arithmetic")
            check((resultant >= d) == (r >= target), "threshold")
            check(max(A+4*(r+3), 5*L) < resultant, "specialized degree")
            if m == 1:
                check(2*L+3*(3*r+6)-6*r == 11*r+30 < 17*r+57, "discriminant")
                check(2*L+3*(5*r+15)-6*r == 17*r+57, "one-coset bound")
        lower.append(target if m > 1 else ceiling(h-57, 17))
    check(lower == [15790318, 2308410, 1154203, 577100, 288548, 144273, 72135, 36066,
                    18031, 9014, 4505, 2251, 1124, 560, 279, 138, 67, 32, 14, 6, 1], lower)
    print("production minima", lower)


def product(*polys):
    out = [1]
    for f in polys:
        out = mul(P, out, f)
    return out


def locator(xs):
    return product(*([(-x) % P, 1] for x in xs))


def derivative(f):
    return trim([i*c % P for i, c in enumerate(f)])


def evaluate(f, x):
    return value(P, f, x)


def determinant(matrix):
    total = 0
    for q in permutations(range(len(matrix))):
        inv = sum(x > y for i, x in enumerate(q) for y in q[i+1:])
        total += (-1)**inv * prod(row[j] for row, j in zip(matrix, q))
    return total % P


def triple(coefficients):
    """Check all ratios vary by evaluating at regular constants."""
    seen = set()
    for x in range(P):
        vals = [evaluate(t, x) for t in coefficients]
        if 0 in vals or len(set(vals)) < 3:
            continue
        a, b, c = (pow(t, -1, P) for t in vals)
        seen.add((a-c)*pow(b-c, -1, P) % P)
    check(len(seen) > 1, "constant marked ratio")


def weighted_log(fs, weights):
    """Product of the factors times the indicated weighted log derivative."""
    out = []
    for i, w in enumerate(weights):
        t = product(*fs[:i], derivative(fs[i]), *fs[i+1:])
        out = add(P, out, t, w)
    return out


def first_order(ells, J, V, N, E, Z, c, W):
    """Build the first-order relation, checking divisibility also at the bad sites."""
    L = product(*ells)
    L2 = []
    for i, j in combinations(range(3), 2):
        L2 = add(P, L2, product(ells[i], ells[j]))
    D = product(V, E, J, N, L)
    const = 4*evaluate(derivative(W), c)*pow(evaluate(W, c), -1, P) % P
    a = weighted_log([V, E, J, N, L], [1, 4, -1, -1, -1])
    a = product([pow(3, -1, P)], add(P, a, D, const))
    b = product([-4*c*pow(3, -1, P) % P], V, E, J, N, N, L2)
    numer = add(P, add(P, product(D, derivative(Z)), product(a, Z), -1), b, -1)
    residual, rem = divrem(P, numer, [-c % P, 0, 0, 0, 1])
    r = len(E)-1
    check(not rem and len(residual) <= 3*r+13, "pole cancellation")

    # Specialize the Sylvester determinant in X,T over F_17. Its restriction
    # to T=X^4 must vanish. Verify a moving ramification point if F_17 has one.
    R = product(J, N, L)
    S = product(V, E, E, E, E)
    test = points = 0
    for x in range(P):
        if not evaluate(D, x):
            continue
        den = evaluate(D, x)
        av, bv, ev = (evaluate(f, x) for f in (a, b, residual))
        scale = den*evaluate(derivative(R), x)*pow(evaluate(R, x), -1, P)+3*av
        for t in range(P):
            g = [evaluate(product(J, N), x)]
            dg = [evaluate(derivative(product(J, N)), x)]
            for ell in ells:
                linear = [(t-c)*evaluate(N, x) % P, evaluate(ell, x)]
                slope = [((t-c)*evaluate(derivative(N), x) + 4*t*evaluate(N, x)) % P,
                         evaluate(derivative(ell), x)]
                dg = add(P, product(g, slope), product(dg, linear))
                g = product(g, linear)
            g = add(P, g, [evaluate(S, x)*evaluate(W, t) % P], -1)
            dg = add(P, dg, [((evaluate(derivative(S), x)*evaluate(W, t)
                                + evaluate(S, x)*4*evaluate(derivative(W), t)) % P)], -1)
            gz = [i*a % P for i, a in enumerate(g)][1:]
            gzz = [i*a % P for i, a in enumerate(gz)][1:]
            step = product(gz, [(bv+ev*(t-c)) % P, av])
            res = add(P, add(P, product([den], dg), step), g, -scale)
            check(len(g) == 4 and len(res) <= 3, "leading cancellation")
            res += [0]*(3-len(res))
            det = determinant([g+[0], [0]+g, res+[0, 0], [0]+res+[0], [0, 0]+res])
            test += int(det != 0)
            if t == pow(x, 4, P):
                check(det == 0 and evaluate(g, evaluate(Z, x)) == 0, "specialization")
            for z in range(P):
                if (evaluate(g, z) == evaluate(gz, z) == 0
                        and evaluate(gzz, z)*evaluate(dg, z) % P):
                    points += 1
                    check(evaluate(res, z), "residual vanishes at a moving branch")
                    f = evaluate(dg, z)
                    fzz = evaluate(gzz, z)
                    p1 = -f % P
                    p2 = p1*f*fzz % P
                    check(p1 and p2, "lost leading derivative")
                    check(2*z*p2 % P == -2*z*f*f*fzz % P, "second mixed branch")
    check(test, "zero generic determinant")
    return points


def finite():
    # F_17 quartet from first-prime-punctured-four-list.md. Rebase on each
    # of the four heads, then use every quarter coset and every union of
    # two eighth cosets. This fixture has no claim at production length.
    field = set(range(1, P))
    A, B = [3, 15, 8, 12, 6, 1], [7, 3, 0, 12, 3]
    lines = [[], [13, 1], [16, 9], [6, 15]]
    locs = [add(P, A, product(B, ell)) for ell in lines]
    sites = [{x for x in field if evaluate(f, x) == 0} for f in locs]
    check(all(len(s) == 5 for s in sites), "fixture")
    J = locator(field-set.union(*sites))
    excess = locator([x for x in field for _ in range(sum(x in s for s in sites)-1)])
    check((len(J), len(excess)) == (3, 7), "marks")
    marked = generic = 0
    for i in range(4):
        unit = pow(locs[i][-1], -1, P)
        ells = [add(P, lines[j], lines[i], -1) for j in range(4) if i != j]
        triple(ells)
        V = product([prod(f[-1]*unit % P for f in locs) % P], excess)
        for m in (1, 2):
            d = 4//m
            roots = {pow(x, d, P) for x in field}
            for chosen in combinations(sorted(roots), m):
                cosets = {x for x in field if pow(x, d, P) in chosen}
                N, E = locator(sites[i]-cosets), locator(cosets-sites[i])
                Z = product([unit], B, E)
                W = locator(roots-set(chosen))
                HX = locator(cosets)
                WX = locator(field-cosets)
                g = product(J, N)
                for ell in ells:
                    g = product(g, add(P, product(N, HX), product(ell, Z)))
                check(g == product(V, E, E, E, E, WX), "cleared cubic")
                marked += 1
                if m == 1:
                    generic += first_order(ells, J, V, N, E, Z, chosen[0], W)
    check((marked, generic) == (128, 51), (marked, generic))
    print("F_17 marked cases", marked, "rational moving branches", generic)


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    finite()
