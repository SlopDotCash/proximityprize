#!/usr/bin/env python3
"""Exact arithmetic replay of FlagBlsHalf; no optimizer is trusted as proof."""
from fractions import Fraction
from math import prod
from replay_layered_bls_half import N, K, D, P, triples, allowance, rectangle, moment

A, M, W, V, C = 728735334, 105, 61, 142, 20
HEIGHTS = [142]+[141]*12+[140]*2+[139,138,135,132,126,126]

def positive(t):
    return min(W if t < 141 else 36, max(0, 179-2*((t+1)//2)))

def cap(t):
    return max(a for a in range(C+1) if t <= HEIGHTS[a])

def layer(m, w, xcap, t):
    result = 0
    for i, j, a in triples(w):
        x = i+j+a
        if x <= min(t, xcap):
            b = t-x
            result += max(0, m-b-min(3*b, 3*(xcap-x), allowance(w,i,j,a)))
    return result

def main():
    rank = source = slope = 0
    for t in range(V+1):
        rank += layer(M,W,positive(t),t)
        count = sum(i+j+a <= min(t,positive(t)) and a <= cap(t)
                    for i,j,a in triples(W))
        source += count*(M*A-D*t)
        slope += count*M
    # Independent loop order: each triple contributes on its actual interval.
    other_rank = other_source = 0
    for i,j,a in triples(W):
        x = i+j+a
        for t in range(x,V+1):
            if positive(t) < x:
                continue
            b = t-x
            depth = b+min(3*b,3*(positive(t)-x),allowance(W,i,j,a))
            other_rank += max(0,M-depth)
            if t <= HEIGHTS[a]:
                other_source += M*A-D*t
    prefix = rectangle(M,W,118)
    tail = sum(layer(M,W,positive(t),t) for t in range(119,V+1))
    assert prefix == 24484557 and tail == 292426
    assert rank == other_rank == prefix+tail == 24776983
    assert source == other_source == 26604083002366272
    assert source-N*rank == 82729280 > 0
    assert slope == 88100985 and source-slope <= N*rank
    u = sum(moment(3,HEIGHTS[a]-a) for a in range(C))
    v = sum(moment(2,t) for t in range(V+1))
    charge = prod(Fraction(N-K+j,A-K+j) for j in range(1,4))*u
    charge += prod(Fraction(N-K+j,A-K+j) for j in range(1,3))*v
    required = (charge.numerator+charge.denominator-1)//charge.denominator
    assert u == 7033344355042752607330717199845296674
    assert v == 116634718331476853787731881
    assert required == 154094857729692129924773222237253539776 <= P//2**128
    assert all(positive(t+1) <= positive(t) for t in range(300))
    assert all(t <= HEIGHTS[a] for t in range(V+1) for a in range(cap(t)+1))
    # Explicit small boundary cases for the evaluator, not evidence of field-uniform rank.
    for m in range(5):
        for w in range(7):
            for vsmall in range(8):
                assert sum(layer(m,w,w,t) for t in range(vsmall+1)) == rectangle(m,w,vsmall)
                assert layer(m,w,0,vsmall) == max(0,m-vsmall)
    print(f'rank={rank}, source={source}, surplus={source-N*rank}, slope={slope}')
    print(f'highMoment={u}, lowMoment={v}, requiredBudget={required}')
    print(f'floor={N-A+1}, originalLeanGain={N-A+1-344871287}, layeredGain={N-A+1-344879748}')
    print('Exact certificate, predecessor failure, independent sums, boundary cases: PASS')

if __name__ == '__main__':
    main()
