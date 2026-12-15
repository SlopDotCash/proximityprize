#!/usr/bin/env python3
"""Exact coupled Paley Wronskians and exterior cancellations. Stdlib, one process."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


def trim(f, p):
    f = [v % p for v in f]
    while f and not f[-1]:
        f.pop()
    return f


def add(f, g, p, scale=1):
    out = list(f) + [0] * max(0, len(g) - len(f))
    for i, x in enumerate(g):
        out[i] += scale * x
    return trim(out, p)


def mul(f, g, p):
    if not f or not g:
        return []
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                out[i+j] += x*y
    return trim(out, p)


def power(u, n, p):
    return [comb(n, i) * pow(u, n-i, p) % p for i in range(n+1)]


def linear(weights, cols, p):
    f = []
    for w, g in zip(weights, cols):
        f = add(f, g, p, w)
    return f


def wr(cols, p):
    # Ordinary derivatives. No restriction on the degree of the determinant.
    matrix = [cols]
    for _ in range(1, len(cols)):
        matrix.append([trim([i*f[i] for i in range(1, len(f))], p)
                       for f in matrix[-1]])
    out = []
    for perm in permutations(range(len(cols))):
        term = [1]
        for i, j in enumerate(perm):
            term = mul(term, matrix[i][j], p)
        inversions = sum(i > j for i, j in combinations(perm, 2))
        out = add(out, term, p, (-1)**inversions)
    return out


def order(f, t, p):
    assert f
    start = len(f)
    while len(f) > 1:
        g = [f[-1]]
        for x in f[-2:0:-1]:
            g.append((x+t*g[-1]) % p)
        if (f[0]+t*g[-1]) % p:
            break
        f = g[::-1]
    return start-len(f)


def bary(A, p):
    return [pow(prod(u-v for v in A if u != v), -1, p) for u in A]


def split(A, V, signs, L, p):
    # Eliminate the low polynomials, carrying along the rational numerators.
    pivots, high = {}, []
    for row in V:
        c = [x*s % p for x, s in zip(row, signs)]
        f = linear(c, [power(u, L-1, p) for u in A], p)
        while f and len(f) in pivots:
            g, v = pivots[len(f)]
            z = -f[-1]*pow(g[-1], -1, p)
            f = add(f, g, p, z)
            c = [(x+z*y) % p for x, y in zip(c, v)]
        if f:
            pivots[len(f)] = f, c
        else:
            num = []
            for u, x in zip(A, c):
                term = [x]
                for v in A:
                    if v != u:
                        term = mul(term, [v, 1], p)
                num = add(num, term, p)
            assert num and len(num) <= len(A)-L
            high.append(num)
    l, k = len(pivots), len(high)
    low = [f for f, _ in pivots.values()]
    return k*(L-l), wr(low, p), wr(high, p), l, k


def check(p, A, V, L, counts):
    a, r = len(A), len(V)
    N = p//2 + L-1
    powers = [power(u, N, p) for u in A]
    W = wr([linear(c, powers, p) for c in V], p)
    if not W:
        return False
    degree = len(W)-1
    assert r*(N+1-a) <= degree <= r*(N+1-r)
    groups = defaultdict(list)
    for t in range(p):
        if -t % p in A:
            continue
        sig = [pow(t+u, p//2, p) for u in A]
        groups[tuple(x*sig[0] % p for x in sig)].append(t)
    groups[(1,)*a].append(None)  # infinity
    for sig, sites in groups.items():
        base, low, high, l, k = split(A, V, sig, L, p)
        budget = l*(L-l)+k*(a-L-k)
        excess = 0
        for t in sites:
            if t is None:
                actual = r*(N+1-r)-degree
                extra = budget-(len(low)-1)-(len(high)-1)
            else:
                actual = order(W, t, p)
                extra = order(low, t, p)+order(high, t, p)
            assert actual == base+extra, (p, A, V, L, t, actual, base, extra)
            excess += extra
            counts[1] += 1
            counts[2] += int(extra > 0 and t is not None)
        assert excess <= budget
        b = len(sites)-int(None in sites)
        if b >= 2:
            charge = sum(order(W, t, p) for t in sites if t is not None)
            assert degree-charge >= r*(p//2-a*b+(b-1)*r)
            # Preserve this repeated pair and add every shift in the other groups.
            more = [x for pattern in groups if pattern != sig
                    for x in groups[pattern] if x is not None]
            if more:
                n = b + len(more)
                used = charge + sum(order(W, x, p) for x in more)
                assert degree-used >= r*(p//2-a*n+(n-1)*r)
            counts[3] += 1
    counts[0] += 1
    return True


def exterior(p, A, L, m, t=None):
    # P_i(X)=X^i, residue P_i(-u)/Q'(-u). Choose signs to fit t if given.
    d = p//2
    N = d+L-1
    signs = [1 if t is None else pow(t+u, d, p) for u in A]
    assert all(signs) and m == len(A)-L-1 and m % 2
    powers = [power(u, N, p) for u in A]
    c = bary([-u for u in A], p)
    fs = [linear([w*s*pow(-u, i, p) for u, w, s in zip(A, c, signs)],
                 powers, p) for i in range(m+1)]
    W = []
    for i in range((m+1)//2):
        W = add(W, wr([fs[i], fs[m-i]], p), p, (-1)**i*comb(m, i))
    assert W
    if p == 101 and A == [1, 4, 9, 16, 25, 36, 49, 64] and m == 3 and t is None:
        terms = [wr([fs[i], fs[3-i]], p) for i in (0, 1)] + [W]
        assert [order(f, 25, p) for f in terms] == [8, 8, 10]
        assert [order(f, 0, p) for f in terms] == [10, 10, 10]
    if t is None:
        assert len(W)-1 == 2*d-3-m
    hits = 0
    for v in range(p):
        if -v % p in A:
            continue
        if len({s*pow(v+u, d, p) % p for u, s in zip(A, signs)}) == 1:
            assert order(W, v, p) == 2*L+m-1
            hits += 1
    assert t is None or hits
    return len(W)-1, hits


def pivots(rows, p):
    basis = {}
    for v in rows:
        v = trim(v, p)
        while v and len(v) in basis:
            z = basis[len(v)]
            v = add(v, z, p, -v[-1]*pow(z[-1], -1, p))
        if v:
            basis[len(v)] = v
    return [j-1 for j in basis]


def span_test(p, a, r, L):
    # Compute the entire product span's ramification from distinct pivot
    # orders. Only jets through n-1+D are ever needed. Stop at full rank.
    A = range(1, a+1)
    subsets = list(combinations(A, r))
    n = len(subsets)
    M = p//2+L-r
    D = (r-1)*n*(n-1)
    assert min(M-n+2, p-M) > (r-1)*(n-1)*(n-2)
    factors = {u: power(u, M, p) for u in A}
    fs = []
    for S in subsets:
        f = [1]
        for u in S:
            f = mul(f, factors[u], p)
        fs.append(f)
    degrees = pivots(fs, p)
    assert len(degrees) == n
    inf = n*r*M-sum(degrees)-n*(n-1)//2
    total = inf
    for t in range(p):
        if -t % p in A:
            continue
        jets = [[1] for S in subsets]
        for j in range(1, n+D):
            # Q f' = M Q' f for f=Q^M normalized at t.
            if j == 1:
                qs = []
                for S in subsets:
                    q = [1]
                    for u in S:
                        q = mul(q, [t+u, 1], p)
                    qs.append(q)
            for f, q in zip(jets, qs):
                y = sum(((M+1)*i-j)*q[i]*f[j-i] for i in range(1, min(j, r)+1))
                f.append(y*pow(j*q[0], -1, p) % p)
            if j >= n-1:
                orders = [j-i for i in pivots([x[::-1] for x in jets], p)]
                if len(orders) == n:
                    total += sum(orders)-n*(n-1)//2
                    break
        else:
            raise AssertionError(t)
    assert total <= D
    print("span p,r,n, infinity, total, cap", p, r, n, inf, total, D)


def boundary_examples():
    # A nondecomposable array can have a decomposable polynomial image.
    p, A = 11, [0, 1, 2, 5, 8, 9]
    c = bary([-u for u in A], p)
    fs = [linear([w*(-1)**j*(-u)**i for j, (w, u) in enumerate(zip(c, A))],
                 [power(u, 6, p) for u in A], p) for i in range(4)]
    u, v = [wr([fs[i], fs[3-i]], p) for i in (0, 1)]
    z = add(u, v, p, -3)
    assert z == wr([add(fs[3], fs[2], p, -1), add(fs[2], fs[1], p, -1)], p)
    assert z == [0]*4 + power(-1, 6, p)
    assert [order(f, 1, p) for f in (u, v, z)] == [4, 4, 6]
    # At 101 all 28 pair powers are independent. At 43 the span is a
    # codimension-two subspace containing a polynomial with zero slack.
    for p, A, M, size in [(101, [1, 4, 9, 16, 25, 36, 49, 64], 52, 28),
                          (43, [9, 10, 13, 14, 15, 16, 23, 24, 35, 40], 21, 41)]:
        pairs = [mul(power(u, M, p), power(v, M, p), p)
                 for u, v in combinations(A, 2)]
        assert len(pivots([f[:size] for f in pairs[:size]], p)) == size
        if p == 43:
            assert all(pow(u+t, M, p) == 1 for u in A for t in (0, 1))
            assert all(f[0] == sum(f) % p == f[-1] == 1 for f in pairs)
            target = [0]*20 + power(-1, 21, p)
            assert len(pivots([*pairs, target], p)) == size
            assert len(target)-1 == order(target, 0, p)+order(target, 1, p)
    print("Boundary examples at 11, 43, 101 verified")


def main():
    boundary_examples()
    span_test(211, 5, 2, 1)
    span_test(401, 5, 3, 2)
    counts = [0]*4
    # All RREF subspaces on four sites over F7, including the full space.
    for r in range(1, 5):
        for piv in combinations(range(4), r):
            slots = [(i, j) for i in range(r) for j in range(piv[i]+1, 4)
                     if j not in piv]
            for vals in product(range(7), repeat=len(slots)):
                V = [[int(j == u) for j in range(4)] for u in piv]
                for (i, j), x in zip(slots, vals):
                    V[i][j] = x
                for L in (1, 2, 3):
                    assert check(7, range(4), V, L, counts)
    print("F7: spaces with L, jet checks, finite extra orders, repeated groups", counts)
    rng = Random(164)
    counts = [0]*4
    dependent = 0
    for p in (11, 17, 31, 43, 59, 101):
        for _ in range(24):
            a = rng.randint(5, min(10, p//2+1))
            A = rng.sample(range(p), a)
            L = rng.randint(1, a-2)
            r = rng.randint(2, min(4, a-L))
            V = []
            for j in range(r):
                S = rng.sample(A, L+1)
                coeff = dict(zip(S, bary(S, p)))
                V.append([coeff.get(u, 0)*rng.choice((-1, 1)) for u in A])
            dependent += int(not check(p, A, V, L, counts))
    print("signed restrictions: same counts", counts, "dependent", dependent)
    # Sharp repeated pattern and a genuine three-way overlap relation.
    p, A = 101, [u for u in range(1, 100)
                 if pow(u, 50, 101) == pow(u+1, 50, 101) == 1][:8]
    V = []
    for u in A[5:]:
        S = A[:5]+[u]
        c = dict(zip(S, bary(S, p)))
        V.append([c.get(x, 0) for x in A])
    assert check(p, A, V, 5, [0]*4)
    W = wr([linear(row, [power(u, 54, p) for u in A], p) for row in V], p)
    assert len(W)-1 == 141 and [order(W, t, p) for t in (0, 1)] == [15, 15]
    print("sharp example", A, "degree 141, orders 15,15")
    cols = [power(u, 51, p) for u in A[:4]]
    rows = []
    for S in combinations(A[:4], 3):
        c = dict(zip(S, bary(S, p)))
        rows.append(linear([c.get(u, 0) for u in A[:4]], cols, p))
    assert all(wr(pair, p) for pair in combinations(rows, 2))
    assert not wr(rows[:3], p)
    cases = hits = 0
    for p in (13, 17, 23, 31, 43, 59, 101, 211):
        for a in range(5, min(p//2+1, 11)+1):
            for m in range(3, a-1, 2):
                for t in (None, 0):
                    A = rng.sample(range(1, p), a)
                    _, n = exterior(p, A, a-m-1, m, t)
                    cases += 1
                    hits += n
    print("alternating sums, perfect shifts", cases, hits)
    print("F101 cubic example degree, hits", exterior(101, [1,4,9,16,25,36,49,64], 4, 3))


if __name__ == "__main__":
    main()
