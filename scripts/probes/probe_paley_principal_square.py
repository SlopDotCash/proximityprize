#!/usr/bin/env python3
"""Check the full Jacobi aggregate and both evaluations of the auxiliary sum."""
from math import gcd


def check(p):
    q = p - 1
    g = next(r for r in range(2, p) if len({pow(r, i, p) for i in range(q)}) == q)
    log = {pow(g, i, p): i for i in range(q)}
    c = [0] + [(-1) ** log[i] for i in range(1, p)]
    eps = c[-1]
    L = [sum(c[y * (y-1) * (y-s) % p] for y in range(p)) for s in range(p)]
    F = [sum(c[s * (s-1) * (s-t) % p] * L[s] for s in range(p)) for t in range(p)]
    jacobi_sq = [0] * q
    for u in range(1, p):
        for v in range(1, p):
            jacobi_sq[log[u*v % p]] += c[1-u]*c[1-v]
    D = [c[1-x] for x in range(p)]
    triple = [eps * sum(D[x*pow(y, -1, p) % p] * L[y] for y in range(1, p))
              for x in range(p)]
    assert sum(D[x]*triple[x] for x in range(1, p)) == -eps*p - 2
    for x in range(2, p):
        t = x * pow(x-1, -1, p) % p
        a = sum(c[(z-1) * (z*z-t) % p] for z in range(p))
        assert a*a - p == D[x] * triple[x]
        U = sum(c[(X*X-t)*(z-1)*(z-X)*((X-1)*z+X-t) % p]
                for X in range(p) for z in range(p))
        assert U == a*a + eps == F[t] + p == F[1-t] + p
        vals = [(z-1)*(z-x)*pow((1-x)*z, -1, p) % p for z in range(2, p) if z != x]
        # Group-ring polynomial of sum_z J_eta^2 eta(R(z)^2).
        poly = [sum(jacobi_sq[(i - 2*log[v]) % q] for v in vals) for i in range(q)]
        assert poly[0] == eps * sum(L[v*v % p] for v in vals)
        assert poly[0] == p*c[x] + 4 + eps*(a*a-p)
        Q = 0
        if q % 4 == 0:
            Q = sum(jacobi_sq[::4]) - sum(jacobi_sq[2::4])
            Q *= sum(c[v] for v in vals)
        e = gcd(q, 4)
        omitted = e * sum(poly[::e])
        assert omitted == 2*(p-3+Q)
        four_d_P = q*poly[0] - omitted
        assert four_d_P - 2*(p+1-Q) == q*(p*c[x] + eps*(a*a-p))
    return p-2


if __name__ == '__main__':
    from argparse import ArgumentParser
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    primes = [p for p in range(3, 102, 2) if all(p % j for j in range(2, p))]
    print(f'{sum(map(check, primes))} ratio cases over {len(primes)} odd primes')
