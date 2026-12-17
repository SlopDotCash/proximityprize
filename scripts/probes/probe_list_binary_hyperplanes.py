#!/usr/bin/env python3
"""Replay binary examples and integer inequalities in list-binary-hyperplanes.md."""

from itertools import combinations
from math import comb, isqrt

from probe_list_relation_degrees import P, direct, kernel, loc

R = 1 << 23
N = 8*R


def check(ok):
    if not ok:
        raise ArithmeticError("binary incidence check failed")


def large_family():
    s = 4*R
    pop = ((4*s-1)*(4*s-2)//6)*(2*(2*s-1))**3
    check(pop > 2**128)
    check(4*s+6*s+R < 2**30)
    check(4*s+R == 34*(1 << 22) and 4*s+R-s//2 < 32*(1 << 22))
    E = [0]+[2**j for j in range(26)]
    total = {0}
    for _ in range(4):
        total = {a+b for a in total for b in E}
    T = sorted(total)
    gaps = [(a, b) for a, b in zip(T, T[1:]) if b-a > R]
    check(gaps == [(7*s//2, 4*s)])
    print("Binary population", pop, "patch locator rank", len(T), "active gap", gaps)


def hyperplanes(grid):
    return [{x for i, x in enumerate(grid) if bin(i & j).count('1') % 2 == k}
            for k in range(2) for j in range(1, len(grid))]


def small_odd_grids():
    for n in [8, 16, 32, 64]:
        root = pow(3, 256//n, P)
        grid = [pow(root, j, P) for j in range(n)]
        check(len(set(grid)) == n)
        sets = hyperplanes(grid)
        t = n//2
        k = 3*n//8
        # One word, separate barycentric checks for each hyperplane.
        rows = []
        for H in sets:
            wt = []
            for x in grid:
                if x not in H:
                    wt.append(0)
                    continue
                denom = 1
                for y in H-{x}:
                    denom = denom*(x-y) % P
                wt.append(pow(denom, -1, P))
            for a in range(t-k):
                rows.append([w*pow(x, a, P) % P for w, x in zip(wt, grid)])
        dim = len(list(kernel(rows, n)))
        check(dim == k)
        if n <= 16:
            pairs, size, _ = direct(sets, k)
            check(size == k and len(pairs) == comb(len(sets), 2))
        print("Dyadic grid over F_257", n, "word dimension", dim)
    # The affine group of the cube is transitive on ordered triples of
    # distinct points. Fixing labels 0,1,2 still covers all incidences.
    grid = [1, 3, 4, 7, 9, 10, 16, 19]
    from itertools import permutations
    tested = 0
    for rest in permutations(grid[3:]):
        sets = hyperplanes(grid[:3]+list(rest))
        polys = [loc(set(grid)-s) for s in sets]
        # t=4 and k=3. The check vectors are locators on this union
        # times fixed nonzero barycentric factors, so need rank five.
        check(not list(kernel(polys, 5)))
        tested += 1
    print("Eight arbitrary sites, labelings fixing first three", tested)


def stepanov(b, k, l, order, width):
    """k unstructured root occurrences, l+1 sampled physical points."""
    n, s = N, N//2
    pool = n-2*b-k
    check(pool >= l+1 and b < R//3+1)
    E = 1+isqrt((k*k*l*n*(n-1))//(4*pool))
    unknowns = (l+1)*width
    costs = order*(width+order-1)+comb(order, 2)*k
    degree = width+order-2
    upper = degree+s+E
    lower = order*(R-b-k)
    wr = l*degree+(k+l)*comb(l, 2)
    check(unknowns > costs and upper < lower and upper < 2**254)
    check(wr < s-l+1)
    print("b at most", b, "k at most", k, "E <", E, "surpluses",
          unknowns-costs, lower-upper, s-l+1-wr)


def main():
    large_family()
    small_odd_grids()
    stepanov(4700, 9400, 47, 36, 493606)
    stepanov((R-1)//3, 6400, 56, 43, 412930)


if __name__ == "__main__":
    main()
