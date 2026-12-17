#!/usr/bin/env python3
"""Exact independent replay of the layered BLS half-rate certificate.

No optimizer output or floating-point computation is trusted by this replay.
Lean kernel checks the rank, source and charge used by the operational theorem.
"""
from fractions import Fraction
from math import prod

N = 2**30
K = 2**29
D = K - 1
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
A, M, V, C = 728862077, 105, 142, 19
HEIGHTS = [142]*8 + [141]*5 + [140]*4 + [138, 136, 136]

def weight(t):
    return 59 if t < 140 else 58 if t == 140 else 53 if t == 141 else 46

def cap(t):
    return max(a for a in range(C+1) if t <= HEIGHTS[a])

def triples(w):
    for a in range(w//3+1):
        for j in range((w-3*a)//2+1):
            for i in range(w-3*a-2*j+1):
                yield i, j, a

def allowance(w, i, j, a):
    z = w-i-2*j-3*a
    return min(3*z, z+i+j, (6*z+3*i)//4)

def rectangle(m, w, v):
    """Independent arithmetic-progression evaluation, as in TriangularThree."""
    result = 0
    for i, j, a in triples(w):
        d = allowance(w, i, j, a)
        count = max(0, v+1-i-j-a)
        cut = min(count, (d+2)//3)
        r = min(cut, (m+3)//4)
        result += r*m-2*r*(r-1)
        h = max(0, m-d-cut)
        r = min(count-cut, h)
        result += r*h-r*(r-1)//2
    return result

def moment(r, x):
    return x*(1+2*K*max(0, x-1))**r

def search_weights():
    """Exact DP over all nonincreasing ceilings in [40,64], with other data fixed.

    This is a reproducible discovery calculation, not an optimality theorem in Lean.
    """
    tables = {}
    for w in range(40, 65):
        counts, ranks = [0]*(V+1), [0]*(V+1)
        for i, j, a in triples(w):
            x = i+j+a
            d = allowance(w, i, j, a)
            for t in range(x, V+1):
                b = t-x
                ranks[t] += max(0, M-b-min(3*b, d))
                if a <= C and t <= HEIGHTS[a]:
                    counts[t] += 1
        tables[w] = (counts, ranks)
    states = {w: (0, ()) for w in tables}
    for t in range(V+1):
        new = {}
        for w, (counts, ranks) in tables.items():
            score, path = min((value for prev, value in states.items() if prev >= w),
                              key=lambda value: (-value[0], value[1]))
            new[w] = (score + counts[t]*(M*A-D*t)-N*ranks[t], path+(w,))
        states = new
    score, path = min(states.values(), key=lambda value: (-value[0], value[1]))
    assert path == tuple(weight(t) for t in range(V+1))
    assert score == 1132146
    print('Fixed-height weight DP: PASS; blocks',
          [(t, w) for t, w in enumerate(path) if t == 0 or w != path[t-1]])


def main():
    rank = source = slope = 0
    for t in range(V+1):
        w = weight(t)
        assert all(t <= HEIGHTS[a] for a in range(cap(t)+1))
        for i, j, a in triples(w):
            if i+j+a > t:
                continue
            b = t-i-j-a
            rank += max(0, M-b-min(3*b, allowance(w, i, j, a)))
            if a <= cap(t):
                source += M*A-D*t
                slope += M
    independent = rectangle(M, 59, 139)
    for t, w in [(140, 58), (141, 53), (142, 46)]:
        independent += rectangle(M, w, t)-rectangle(M, w, t-1)
    assert rank == independent == 22923146
    assert source == 24613540598990450
    assert source-N*rank == 1132146 > 0
    assert source-slope <= N*rank  # same profile fails one agreement lower
    u = sum(moment(3, HEIGHTS[a]-a) for a in range(C))
    v = sum(moment(2, t) for t in range(V+1))
    num = (N-K+1)*(N-K+2)*((N-K+3)*u+(A-K+3)*v)
    den = (A-K+1)*(A-K+2)*(A-K+3)
    charge = prod(Fraction(N-K+j, A-K+j) for j in range(1,4))*u
    charge += prod(Fraction(N-K+j, A-K+j) for j in range(1,3))*v
    assert charge == Fraction(num, den)
    required = (num+den-1)//den
    assert required <= P//2**128
    assert all(weight(t+1) <= weight(t) for t in range(V))
    print(f'rank={rank}, source={source}, surplus={source-N*rank}, slope={slope}')
    print(f'highMoment={u}, lowMoment={v}, requiredBudget={required}')
    print(f'floor={N-A+1}, gain={N-A+1-344871287}')
    print('Exact source, rank, charge, and predecessor failure: PASS')

if __name__ == '__main__':
    main()
    import sys
    if '--search' in sys.argv:
        search_weights()
