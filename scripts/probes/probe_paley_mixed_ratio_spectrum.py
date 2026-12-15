#!/usr/bin/env python3
"""Integer checks of the mixed-ratio histogram and shifted Jacobi identity."""
from itertools import combinations, permutations
from random import Random


def check(p, A, C):
    q = p-1
    g = next(x for x in range(2,p) if len({pow(x,j,p) for j in range(q)}) == q)
    log = {pow(g,j,p):j for j in range(q)}
    chi = [0] + [(-1)**log[j] for j in range(1,p)]
    X = [0]*p
    Y = [0]*p
    for a,aa in permutations(A,2):
        for b,bb in permutations(C,2):
            d = pow((a-bb)*(aa-b), -1, p)
            x = (a-b)*(aa-bb)*d % p
            y = (a-aa)*(bb-b)*d % p
            assert (1-x) % p == y
            X[x] += 1
            Y[y] += 1
    m,n = len(A),len(C)
    L = m*(m-1)*n*(n-1)
    assert sum(X) == sum(Y) == L
    assert sum(x*x for x in X) == sum(y*y for y in Y)
    assert all(X[x] == X[pow(x,-1,p)] for x in range(1,p))
    k = sum(X[x]*chi[x] for x in range(p))
    assert k + m*n*(m+n-1) == sum(
        sum(chi[a-b]*chi[aa-b] for b in C)**2 for a in A for aa in A)
    # Group-ring coefficients of J(chi,theta^{-1}).
    J = [0]*q
    for y in range(1,p):
        J[-log[y]] = chi[1-y]
    for s in range(1,p):
        V = [0]*q
        for x in range(1,p):
            if x != s:
                V[log[(1-x*pow(s,-1,p))%p]] += X[x]
        if s == 1:
            assert all(V[log[y]] == Y[y] for y in range(1,p))
        # Averaging over theta extracts the constant coefficient.
        assert chi[s]*sum(J[-i]*V[i] for i in range(q)) + chi[s]*X[s] == k
    return sum(x*x for x in X), L


if __name__ == '__main__':
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    count = charts = 0
    p = 11
    for m,n in ((2,2),(2,3)):
        total = samples = 0
        for A in combinations(range(p),m):
            for C in combinations(sorted(set(range(p))-set(A)),n):
                u,L = check(p,A,C)
                total += u
                samples += 1
        assert total*(p-7) <= samples*(4*L*(p-7)+L*L)
        count += samples
        charts += samples*(p-1)
    rng = Random(20261212)
    for p in (13,17,19,23,29,31,37,41,43):
        for _ in range(9):
            m,n = rng.randint(4,6),rng.randint(4,6)
            data = rng.sample(range(p),m+n)
            check(p,data[:m],data[m:])
            count += 1
            charts += p-1
    print(f'{count} rectangles, {charts} shifted Jacobi inversions')
