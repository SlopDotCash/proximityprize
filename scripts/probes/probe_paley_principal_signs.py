#!/usr/bin/env python3
"""Exact group-ring tests for principal-series sign contributions."""
from itertools import combinations
from math import gcd


def primitive(p):
    return next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)


def check(p):
    q = p-1
    log = {pow(primitive(p),i,p):i for i in range(q)}
    chi = [0] + [(-1)**log[i] for i in range(1,p)]
    f = [chi[x]*chi[x-1] for x in range(p)]

    def rejected_only(v):
        # Fourier support contained in characters of order dividing 4.
        length = gcd(4,q)
        assert all(x==v[i%length] for i,x in enumerate(v))

    # Twice the eigenvalue as a polynomial in the freely chosen root eta.
    twice = [0]*q
    jacobi = [0]*q
    for x in range(p):
        for y in range(p):
            if x!=y:
                twice[2*log[(x-y)%p]%q] += f[x]*f[y]
            if x!=1 and y!=1:
                i = log[(1-x)*(1-y)%p]
                jacobi[i] += chi[x]*chi[y]*(1+chi[(1-x)*(1-y)%p])
    rejected_only([u-v for u,v in zip(twice,jacobi)])

    def det(x,y):
        return 1 if x==p else -1 if y==p else x-y

    def kernel(s,t):
        i,j = s
        k,l = t
        return chi[(det(i,k)*det(i,l)*det(j,k)*det(j,l))%p]

    def phase(s,t):
        if t in s:
            return None
        a,b = s
        return 2*(log[det(t,a)%p]+log[det(t,b)%p]-log[det(a,b)%p])%q

    pairs = list(combinations(range(p+1),2))
    tests = 0
    for s in pairs:
        h = [0]*q
        for t in pairs:
            val = phase(t,p)
            if val is not None:
                h[val] += 2*kernel(s,t)
        v = phase(s,p)
        if v is not None:
            h = [x-twice[(i-v)%q] for i,x in enumerate(h)]
        rejected_only(h)
        tests += 1
    # Check the exact rational-map multiplicities on one representative per orbit.
    for u in range(2,p):
        d = [0]*p
        for z in range(p):
            if z not in (0,1,u):
                d[z*pow((z-1)*(z-u),-1,p)%p] += 1
        assert sum(d)==p-3
        for x in range(1,p):
            disc = (1+(1+u)*x)**2-4*u*x*x
            assert d[x]==1+chi[disc%p]
    return tests


if __name__ == '__main__':
    from argparse import ArgumentParser
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    primes = (7,11,13,17,19,23,29,31,37)
    total = sum(check(p) for p in primes)
    print(f'{len(primes)} Jacobi identities, {total} pair eigenvalue coordinates, '
          f'{sum(p-2 for p in primes)} discriminant histograms')
