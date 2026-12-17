#!/usr/bin/env python3
"""Compare relation degrees with direct hit equations without constructing a reduced basis."""

from itertools import combinations
from random import Random

P = 257


def check(ok):
    if not ok:
        raise ArithmeticError("relation filtration mismatch")


def kernel(rows, w):
    """A nullspace basis, one vector per free coordinate."""
    a = [r.copy() for r in rows]
    pivots, free = [], []
    for j in range(w):
        i = len(pivots)
        src = next((l for l in range(i, len(a)) if a[l][j]), None)
        if src is None:
            free.append(j)
            continue
        a[i], a[src] = a[src], a[i]
        inv = pow(a[i][j], -1, P)
        a[i] = [x*inv % P for x in a[i]]
        for l, row in enumerate(a):
            if l != i and row[j]:
                a[l] = [(x-row[j]*y) % P for x, y in zip(row, a[i])]
        pivots.append(j)
    for j in free:
        v = [0]*w
        v[j] = 1
        for row, pivot in zip(a, pivots):
            v[pivot] = (-row[j]) % P
        yield v


def loc(roots):
    v = [1]
    for x in sorted(roots):
        v = [(a-x*b) % P for a, b in zip([0]+v, v+[0])]
    return v


def ev(v, x):
    y = 0
    for a in reversed(v):
        y = (y*x+a) % P
    return y


def direct(sets, k):
    """Force equality only on marked hits. Leave every other site free."""
    m = len(sets)
    constraints, used = [], {}
    for i, s in enumerate(sets):
        for x in s:
            j = used.setdefault(x, i)
            if i == j:
                continue
            row = [0]*(m*k)
            for a in range(k):
                row[k*i+a] = pow(x, a, P)
                row[k*j+a] = -row[k*i+a] % P
            constraints.append(row)
    ker = list(kernel(constraints, m*k))
    pairs = {(i, j) for i, j in combinations(range(m), 2)
             if all(v[i*k:(i+1)*k] == v[j*k:(j+1)*k] for v in ker)}
    extras = {(i, x) for i, s in enumerate(sets) for x, j in used.items() if x not in s
              and all(ev(v[k*i:k*(i+1)], x) == ev(v[k*j:k*(j+1)], x) for v in ker)}
    return pairs, len(ker), extras


def trial(sets):
    t, m = len(sets[0]), len(sets)
    union = set().union(*sets)
    r = len(union)-t
    polys = [loc(union-set(s)) for s in sets]
    samples = [x for x in range(P) if x not in union][:t]
    prev, rank, degrees = 0, 0, []
    forced, profile = set(), []
    for d in range(t+1):
        w = d+1
        rows = [[p[z-j] if 0 <= z-j <= r else 0 for p in polys for j in range(w)]
                for z in range(r+w)]
        rel = list(kernel(rows, w*m))
        new = len(rel)-prev
        check(new >= rank)
        degrees.extend([d]*(new-rank))
        prev, rank = len(rel), new
        if d == t:
            break
        actual, dim, extras = direct(sets, t-d)
        vanish = set()
        for x in union:
            syz = [[ev(row[i*w:(i+1)*w], x) for i in range(m)] for row in rel]
            ann = list(kernel(syz, m))
            check(len(ann) == m-rank)
            vanish.update((i, x) for i in range(m) if all(y[i] == 0 for y in ann))
        check(extras == vanish)
        pred = set(combinations(range(m), 2))
        for x in samples[:t-d]:
            vals = [ev(p, x) for p in polys]
            syz = [[ev(row[i*w:(i+1)*w], x) for i in range(m)] for row in rel]
            ann = list(kernel(syz, m))
            check(len(ann) == m-rank)
            pred = {(i, j) for i, j in pred if
                    all((y[i]*vals[j]-y[j]*vals[i]) % P == 0 for y in ann)}
        check(actual == pred and forced <= pred)
        forced = pred
        profile.append((t-d, dim))
    check(len(degrees) == m-1 and sum(degrees) == r)
    for k, dim in profile:
        check(dim == k+sum(max(0, u-(t-k)) for u in degrees))
    return degrees


def main():
    rng = Random(122026)
    cases = 0
    for n, t in [(4, 2), (5, 3), (5, 4)]:
        grid = range(1, n+1)
        choices = tuple(combinations(grid, t))
        for width in range(2, len(choices)+1):
            for sets in combinations(choices, width):
                trial(sets)
                cases += 1
    print("Exhaustive families", cases)
    grid = [pow(3, 16*i, P) for i in range(16)]
    check(len(set(grid)) == 16)
    dispersed = 0
    for t in [4, 6, 8, 10]:
        choices = list(combinations(grid, t))
        for _ in range(12):
            trial(rng.sample(choices, rng.randrange(3, 10)))
            dispersed += 1
    print("Additional dyadic families", dispersed)
    slopes = [1, 2, 4, 8]
    family = [{(-s-a) % P for a in slopes if s != a} for s in slopes]
    family[0].remove((-1-8) % P)
    family[0].add(0)
    pairs, dim, extras = direct(family, 2)
    check(not pairs and (0, (-1-8) % P) in extras)
    print("Four lines, dimension and forced hits", dim, sorted(extras), "degrees", trial(family))
    n = 2**30
    from math import comb
    for denominator, t, cap in [(2, 549453858, 41), (4, 278921216, 75),
                                (8, 142606336, 110), (16, 71303168, 238)]:
        k = n//denominator
        check((n-t)//(t-k+1) == cap)
        zeros = next(j for j in range(1, 200) if 2**128*comb(t, j) < comb(n, j))
        check(zeros == {2: 133, 4: 66, 8: 44, 16: 33}[denominator])
        print("Rate 1/"+str(denominator), "agreements", t, "parameter count at most", cap,
              "zero set size", zeros)


if __name__ == "__main__":
    main()
