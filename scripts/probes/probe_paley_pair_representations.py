#!/usr/bin/env python3
"""Exact checks for the orbit formula in paley-pair-representations.md."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from random import Random


def group(p):
    for k in range(4):
        for tail in product(range(p), repeat=3-k):
            a, b, c, d = (0,)*k + (1,) + tail
            if (a*d-b*c) % p:
                yield a,b,c,d


def permutation(g, p):
    a,b,c,d = g
    out = []
    for x in range(p+1):
        num, den = (a,c) if x == p else (a*x+b,c*x+d)
        out.append(num*pow(den,-1,p) % p if den % p else p)
    return out


def label(x,y,p):
    a,b = x
    c,d = y
    if x == y:
        return 'same'
    if a == c:
        return 'first'
    if b == d:
        return 'second'
    return (a-b)*(c-d)*pow((a-d)*(c-b),-1,p) % p


def check(p, pairs, perms, rng):
    m = len(pairs)
    weights = {s:rng.randrange(-3,4) for s in pairs}
    signs = {s:(1 if pow(s[0]-s[1],(p-1)//2,p)==1 else -1) for s in pairs}
    totals, counts = Counter(), Counter()
    for x,y in product(pairs,repeat=2):
        t = label(x,y,p)
        totals[t] += signs[x]*weights[y]
        counts[t] += 1
    four = sum(k*k for t,k in counts.items() if isinstance(t,int))
    expected = (p-1)*totals['same']**2
    expected += sum(v*v for t,v in totals.items() if t!='same')
    actual = swapped = 0
    for perm in perms:
        direct = reverse = size = 0
        for x in pairs:
            y = perm[x[0]],perm[x[1]]
            if y in signs:
                direct += signs[x]*signs[y]
                reverse += weights[x]*weights[y]
            size += y[::-1] in signs
        actual += direct*reverse
        if size >= 2:
            hit = [(a,b) for a,b in pairs if (perm[b],perm[a]) in signs]
            swapped += sum(a!=c and b!=d for (a,b),(c,d) in product(hit,repeat=2))
    assert expected == actual
    assert swapped == four and counts['same'] == m


def main():
    rng = Random(22031)
    matrices = rectangles = 0
    for p in (5,7,11,13,17,19,23):
        gs = list(group(p))
        assert len(gs) == (p-1)*p*(p+1)
        perms = [permutation(g,p) for g in gs]
        assert len(set(map(tuple,perms))) == len(gs)
        dilation = [perm for perm in perms if perm[0]==0 and perm[p]==p]
        orbits = {min((g[a],g[b]) for g in dilation)
                  for a,b in product(range(p+1),repeat=2) if a!=b}
        assert len(orbits) == p+4
        for a,b,c,d in gs:
            if c:
                u, v = a*pow(c,-1,p)%p, d*pow(c,-1,p)%p
                w = (b-u*c*v)%p
                assert w and ((v*c)%p,(w+v*c*u)%p,c,(c*u)%p)==(d,b,c,a)
        matrices += len(gs)
        for m,n in ((1,2),(2,2),(2,3),(3,3),(3,4),(4,5)):
            if m+n>p:
                continue
            x = rng.sample(range(p),m+n)
            check(p,list(product(x[:m],x[m:])),perms,rng)
            rectangles += 1
    print(f'{matrices} projectivities, {rectangles} weighted orbit and swap identities')


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
