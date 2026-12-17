#!/usr/bin/env python3
"""Exact continuation ranks for the diagonal filtration of #4779.

Orbit coordinates, no factorials. Sparse coefficient equations and independent
dense grid evaluations. See projected-lifts.md for the proof and scope.
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement as mons
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

P1 = 2**30 * (2**128+192)+1
P2 = 2**30 * (2**129+13)+1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def domain(n, p):
    for a in range(2, p):
        z = pow(a, (p-1)//n, p)
        if pow(z, n//2, p) == p-1:
            return [pow(z, j, p) for j in range(n)]
    raise ValueError


def polynomial(points, p):
    coeff = [1]
    for x in points:
        coeff = [(a - x*b) % p for a, b in zip([0]+coeff, coeff+[0])]
    return coeff


def ev(f, x, p):
    return sum(a*pow(x, j, p) for j, a in enumerate(f)) % p


def sparse_rank(rows, p):
    pivots = {}
    for row in rows:
        while row:
            j = max(row)
            v = row[j]
            if j not in pivots:
                scale = pow(v, -1, p)
                pivots[j] = {i: a*scale % p for i, a in row.items()}
                break
            for i, a in pivots[j].items():
                val = (row.get(i, 0)-a*v) % p
                if val:
                    row[i] = val
                else:
                    row.pop(i, None)
    return len(pivots)


def profile(n, k, p):
    """Fourier coefficient equations in the monomial and tied-endpoint bases."""
    e = n-k-1

    def rows(d, previous):
        for I in mons(range(k), d-1):
            R = [defaultdict(int) for _ in range(n)]
            for j in range(e):
                for h in ((0, e) if j == 0 else (j,)):
                    for i in range(k):
                        R[h+i][d, tuple(sorted(I+(i,))), j] += 1
                    if previous:
                        R[(h+k) % n][d-1, I, j] -= 1
                        R[(h-1) % n][d-1, I, j] += 1
            for row in R:
                yield {i: v % p for i, v in row.items() if v % p}

    @cache
    def null(a, end):
        r = sparse_rank((row for d in range(max(1, a), end+1)
                         for row in rows(d, d > a)), p)
        return e*sum(comb(k+d-1, d) for d in range(a, end+1))-r
    return null


def projected(null, m, b):
    return [null(a, a+b)-null(a+1, a+b) for a in range(m)]


def echelon(rows, p):
    """Left-to-right elimination on a dense matrix, retaining a basis of its row space."""
    basis = {}
    for row in rows:
        r = [x % p for x in row]
        for j in range(len(r)):
            x = r[j]
            if x == 0:
                continue
            if j not in basis:
                scale = pow(x, -1, p)
                basis[j] = [v*scale % p for v in r]
                break
            r = [(v-x*y) % p for v, y in zip(r, basis[j])]
    return list(basis.values())


def grid_null(U, V, y, p):
    """Use values at actual sites. U, V are lists of row vectors in grid coordinates."""
    r, m = len(U), len(V)

    @cache
    def null(a, end):
        columns = {(I, j): c for c, (I, j) in enumerate(
            (I, j) for d in range(a, end+1) for I in mons(range(r), d) for j in range(m))}

        def rows():
            for d in range(max(a, 1), end+1):
                for I in mons(range(r), d-1):
                    for x, yx in enumerate(y):
                        row = [0]*len(columns)
                        for j, v in enumerate(V):
                            for i, u in enumerate(U):
                                row[columns[tuple(sorted(I+(i,))), j]] = u[x]*v[x]
                            if d > a:
                                row[columns[I, j]] = -yx*v[x]
                        yield row
        return len(columns)-len(echelon(rows(), p))
    return null


def words(xs, y, k, marks, p):
    """Reconstruct messages independently by Lagrange interpolation on marked sites."""
    messages, locators = [], []
    for S in marks:
        T = sorted(S)[:k]
        f = [0]*k
        for i in T:
            co = polynomial((xs[j] for j in T if i != j), p)
            c = y[i]*pow(ev(co, xs[i], p), -1, p)
            f = [(a+c*b) % p for a, b in zip(f, co)]
        messages.append(f)
        assert all(ev(f, xs[i], p) == y[i] for i in S)
        locators.append(polynomial((x for i, x in enumerate(xs) if i not in S), p))
    assert len(set(map(tuple, messages))) == len(marks)
    return messages, locators


def family(n, k, p):
    xs = domain(n, p)
    y = [(x**k-pow(x, -1, p)) % p for x in xs]
    marks = [S for S in combinations(range(n), k+1) if prod(xs[i] for i in S) % p == 1]
    fs, ls = words(xs, y, k, marks, p)
    assert len(marks) == comb(n, k+1)//n
    for S, f, L in zip(marks, fs, ls):
        assert f == [(-c) % p for c in polynomial((xs[i] for i in S), p)[1:-1]]
        assert L[0] == L[-1] == 1
    u = echelon(([a-b for a, b in zip(f, fs[0])] for f in fs), p)
    v = echelon(ls, p)
    assert (len(u), len(v)) == (k, n-k-1)
    return xs, y, fs, ls


def scaling():
    for n, k, sums, stop in [(8, 2, [11, 7, 7], 4), (8, 4, [11, 7, 7], 3),
                             (16, 2, [79, 59, 45, 37, 35, 35], 12),
                             (16, 4, [781, 512, 390], 11),
                             (32, 2, [407, 355, 309, 269, 235, 207, 185, 169, 159, 155], 28)]:
        p, e = 65537, n-k-1
        _, _, fs, _ = family(n, k, p)
        null = profile(n, k, p)
        for b, want in enumerate(sums):
            row = projected(null, e, b)
            if k == 2:
                assert row == [e]+[max(0, e-1-a-min(2*b, 2*a-1)) for a in range(1, e)]
            print(n, k, b, sum(row), flush=True)
            assert sum(row) == want
        if (n, k) == (16, 4):
            assert null(0, 10) == 328
        t = max(e, stop)
        print(n, k, "stop", stop, null(0, stop), null(0, t), null(0, t+1), flush=True)
        assert null(0, stop) == null(0, t) == null(0, t+1) == len(fs)


def septic(p):
    xs = domain(16, p)
    z = xs[1]
    syndrome = [-z, z*z+2*z**4, -2*z+z**3, -z**4, -z**5, 2+z**6, 2*z**5+z**7, 1]
    y = [sum(s*pow(x, 15-i, p) for i, s in enumerate(syndrome)) % p for x in xs]
    masks = [63, 2016, 3596, 5418, 9001, 9382, 14896, 17061, 33187, 43176, 45202, 49864, 57442]
    marks = [[i for i in range(16) if not (mask | (mask == 3596)) >> i & 1] for mask in masks]
    fs, ls = words(xs, y, 8, marks, p)
    assert [sum(1 << i for i, x in enumerate(xs) if ev(f, x, p) != y[i]) for f in fs] == masks
    u, v, w = translated(xs, y, fs, ls, p)
    null = grid_null(u, v, w, p)
    row = [null(2, d)-null(3, d) for d in (2, 3)]
    print("septics", p, len(u), len(v), row, flush=True)
    assert row == [68, 64]


def translated(xs, y, fs, ls, p):
    center = [(a-ev(fs[0], x, p)) % p for a, x in zip(y, xs)]
    def values(ps):
        return [[ev(f, x, p) for x in xs] for f in echelon(ps, p)]
    return values(([a-b for a, b in zip(f, fs[0])] for f in fs)), values(ls), center


def pilot():
    for p in [97, 65537, P1, P2, BLS]:
        for k in (2, 4):
            xs, y, fs, ls = family(8, k, p)
            u, v, w = translated(xs, y, fs, ls, p)
            assert len(fs) == 7
            m = len(v)
            f = profile(8, k, p)
            g = grid_null(u, v, w, p)
            for depth in (0, 1, 2):
                a = projected(f, m, depth)
                assert projected(g, m, depth) == a
                print("pilot", p, k, depth, a, flush=True)
                if depth == 0:
                    assert a == ([5, 3, 2, 1, 0] if k == 2 else [3, 5, 3])
                else:
                    assert a == ([5, 2, 0, 0, 0] if k == 2 else [3, 4, 0])
            if p == 97:
                # Invertible shear in both spaces. Pack the two rows (f, 2f+1)
                # by (a,b) -> a+3b. Translation cancels the constant term.
                us = [r[:] for r in u]
                vs = [r[:] for r in v]
                us[0] = [(a+b) % p for a, b in zip(*u[:2])]
                vs[0] = [(a+3*b) % p for a, b in zip(*v[:2])]
                packed = grid_null(us, vs, [7*x % p for x in w], p)
                assert projected(packed, m, 1) == projected(g, m, 1)
                for x, row in enumerate(y):
                    assert all((ev(msg, xs[x], p) == row) ==
                               ((7*ev(msg, xs[x], p)+3) % p == (7*row+3) % p) for msg in fs)
    for p in [97, 65537]:
        septic(p)


def shortening_and_extra():
    p = 97
    xs = domain(8, p)
    y = [(x**4-pow(x, -1, p)) % p for x in xs]
    v = [[1+x**3 for x in xs], xs, [x*x for x in xs]]
    u = [[x**i for x in xs] for i in range(4)]
    # U' is the kernel of the point condition f(0)=0. The ambient tail
    # accepts at least two independent leading degree-one tensors here.
    parent = grid_null(u, v, y, p)
    child = grid_null(u[1:], v, y, p)
    assert projected(parent, 3, 0) == [3, 5, 3]
    assert projected(parent, 3, 1) == [3, 4, 0]
    assert projected(child, 3, 0) == [3, 3, 1]
    assert projected(child, 3, 1) == [2, 0, 0]
    # One extra hit. All four sites carry a zero, two-dimensional messages,
    # three marked hits. The local length is three despite a single solution.
    xs = domain(4, p)
    full = [[1]*4, xs]
    null = grid_null(full, full, [0]*4, p)
    assert [null(0, i) for i in range(4)] == [2, 3, 3, 3]
    print("shortening and extra-hit controls passed")


def bls():
    # Product rank bounds use only the stated written geometric inputs.
    n, A = 2**30, 549453955
    D, e, B = n//2-1, n-A, BLS//2**128
    g = A-D
    C = A//g
    assert C == 43 and comb(134, 54) < B

    @cache
    def w(a, i, j):
        if a == 0:
            return j
        if i == 1 or a >= j:
            return 0
        if i == 2:
            return max(0, j-7-a)
        if a == 1:
            if j == 2:
                return i-min(i, 14)
            return i*j - (i+j+min(i+j-3, i+4, 12))
        return w(a, i-1, j)+w(a-1, i, j-1)

    results = {}
    for r in [*range(55, 62), *range(73, 80)]:
        m = 135-r
        l = (m-1)//2
        assert C <= r and e < l*A and e < 2*l*g
        assert comb(136, r) < (r+1-C)*B
        results[r] = sum(w(a, r, m) for a in range(m))
    assert [r for r, count in results.items() if count > B] == [61, 73]
    print("conditional ceilings", results)
    assert max(v for v in results.values() if v <= B) == 142993518122329018319054729389638646656


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--quick", action="store_true", help="omit the larger sparse checks")
    args = parser.parse_args()
    bls()
    shortening_and_extra()
    pilot()
    if not args.quick:
        scaling()
