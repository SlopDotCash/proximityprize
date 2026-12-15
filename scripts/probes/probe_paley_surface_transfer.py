#!/usr/bin/env python3
"""Exact checks for paley-surface-transfer.md. Standard library, single process."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb, factorial, prod


def require(cond, evidence):
    if not cond:
        raise ArithmeticError(evidence)


def matchings(items):
    if not items:
        yield ()
        return
    a, *tail = items
    yield from matchings(tail)
    for i, b in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i+1:]):
            yield ((a, b),) + rest


def lie(n, matches):
    # Row masks of L_i. Multiplication by J on the right is invertible.
    full = (1 << n) - 1
    gens, pivots = [], {}

    def insert(rows):
        v = sum(x << (n*i) for i, x in enumerate(rows))
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                return
            v ^= pivots[k]
        raise ArithmeticError((n, matches))

    def mul(a, b):
        for x in a:
            out = 0
            while x:
                bit = x & -x
                x ^= bit
                out ^= b[bit.bit_length()-1]
            yield out

    for i, pairs in enumerate(matches):
        a = [0]*n
        a[i] = full ^ (1 << i)
        for u, v in pairs:
            a[u] = a[v] = (1 << u) | (1 << v)
        require(not any(mul(a, a)), (n, i, a))
        insert(a)
        for b in gens:
            insert([x ^ y for x, y in zip(mul(a, b), mul(b, a))])
        gens.append(a)
    require(len(pivots) == n*(n+1)//2, n)


def rank_checks():
    for n in (2, 4, 6):
        count = 0
        for ms in product(*(matchings(range(i)) for i in range(n))):
            lie(n, ms)
            count += 1
        print(f"dimension {n}: {count} triangular systems, rank {n*(n+1)//2}")
    for n in (8, 10, 16, 24):
        # Consecutive sites, maximal simultaneous collisions.
        lie(n, [tuple((u, i-1-u) for u in range(i//2)) for i in range(n)])


def pencils(p):
    sq = {x*x % p for x in range(1, p)}
    d = next(x for x in range(1, p) if x not in sq)
    chi = [0]+[1 if x in sq else -1 for x in range(1, p)]
    line = list(range(p+1))
    # (D, P0, P1) evaluated on a finite site, or at infinity.
    for kind, points in [
        ("double", [(1, a*a, a) for a in range(p)]),
        ("split", [(a, a*a, 1) for a in range(1, p)]),
        ("nonsplit", [(a*a-d, 1, a) for a in range(p)]+[(1, 0, 0)])]:
        pts = [(u*pow(e, -1, p) % p, v*pow(e, -1, p) % p)
               for e, u, v in points[:6]]
        r, m = 2, len(pts)
        v1 = v2 = 0
        collision = 0
        for t in line:
            xs = [v if t == p else (u+t*v) % p for u, v in pts]
            collision += int(len(set(xs)) < m)
            cols = [tuple(1 if y == p else chi[(x-y) % p] for x in xs) for y in line]
            pairs = [tuple(a*b for a, b in zip(u, v)) for u, v in combinations(cols, 2)]
            diag = sum(sum(x*x for x in col)**(2*r) for col in cols)
            g = sum(sum(x*y for x, y in zip(u, v))**(2*r)
                    for u, v in combinations(cols, 2))*2
            h = sum(sum(col)**(2*r) for col in pairs)
            require(g == 2*h, (kind, t, g, h))
            # Direct tuple expansion, including zeros, repetitions and collisions.
            gross = off = 0
            for I in product(range(m), repeat=2*r):
                signs = [prod(col[i] for i in I) for col in cols]
                tr = sum(signs)
                gross += tr*tr
                off += (tr*tr-sum(z*z for z in signs))//2
            require((gross, off) == (g+diag, h), (p, kind, t))
            v1 += g
            v2 += h
        require(v1 == 2*v2, kind)
        print(f"p={p} {kind}: collisions {collision}, ordered numerator {v1}")


def moments(weights, deg):
    # Average over all independent signs by repeated binomial convolution.
    a = [1]+[0]*deg
    for w in weights:
        a = [sum(comb(j, k)*w**k*a[j-k] for k in range(0, j+1, 2))
             for j in range(deg+1)]
    return a


def planted(p):
    b = 1
    while (b+1)**4 <= p:
        b += 1
    count = p+1-6
    # Six distinct branch sites. One shared sign replaces b independent ones.
    mm = moments([b]+[1]*(count-b), 8)
    require(mm[2]-count == b*(b-1), (p, b))
    for k in (2, 4, 6, 8):
        gauss = prod(range(1, k, 2))*p**(k//2)
        require((mm[k]-gauss)**2 <= factorial(k)**2*p**(k-1), (k, p))
    if p == 17:
        brute = [sum(sum(w*x for w, x in zip([b]+[1]*(count-b), s))**k
                     for s in product((-1, 1), repeat=count-b+1))
                 for k in range(9)]
        # Full stable-range moments need not satisfy the USp(4) relation.
        finite = p + 1 - 6
        residual = mm[4] + (3 * finite + 2 - 6 * p) * mm[2]
        require(residual == -360, residual)
        require(brute == [x*2**(count-b+1) for x in mm], brute)
    print(f"p={p} block={b} excess={mm[2]-count} fourth residual={mm[4]-3*p*p}")


def anchored(p):
    # Direct PGL enumeration versus the affine chart fixing one incidence.
    line = range(p+1)
    Y = set(range(4))
    U = {i*i % p for i in range(p)} | {p}
    charts = [[(p if x == r else 0 if x == p else pow(x-r, -1, p))
               for x in line] if r != p else list(line) for r in line]
    direct = [0]*(len(Y)+1)
    pinned = [0]*len(Y)
    fixed = 0
    maps = 0
    for a, b, c, d in product(range(p), repeat=4):
        if (a*d-b*c) % p == 0 or (a or b or c or d) != 1:
            continue
        def act(x, a=a, b=b, c=c, d=d):
            u, v = (a, c) if x == p else (a*x+b, c*x+d)
            return u*pow(v, -1, p) % p if v % p else p
        direct[sum(act(y) in U for y in Y)] += 1
        maps += 1
        if not (b == c == 0 and a == d):
            q = sum(act(x) == x for x in line)
            require(q <= 2, (p, a, b, c, d))
            fixed += q
    for y, z in product(Y, U):
        inputs = [charts[y][x] for x in Y-{y}]
        outputs = {charts[z][x] for x in U-{z}}
        for slope, shift in product(range(1, p), range(p)):
            pinned[sum((slope*x+shift) % p in outputs for x in inputs)] += 1
    require(maps == p**3-p and fixed == (p+1)*(p*(p-1)-1), p)
    require(pinned == [i*direct[i] for i in range(1, len(direct))], (p, direct, pinned))
    print(f"p={p} PGL={maps} rich histogram={direct}")


if __name__ == "__main__":
    rank_checks()
    for prime in (7, 11, 17):
        pencils(prime)
        anchored(prime)
    for prime in (17, 101, 1009, 10007):
        planted(prime)
