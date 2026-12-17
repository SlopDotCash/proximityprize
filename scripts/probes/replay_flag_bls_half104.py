#!/usr/bin/env python3
"""Exact replay of FlagBlsHalf104, including an independent shifted-rank sum.

Only integer and Fraction arithmetic is used. This is a fixed certificate,
not an assertion that the true list threshold or the shape is optimal.
"""
from fractions import Fraction
from math import prod
from replay_layered_bls_half import N, K, D, P, triples, rectangle, moment
from replay_flag_bls_half import layer

A, M, W, V, C = 728733033, 104, 61, 140, 20
HEIGHTS = [140]*17 + [139, 137, 136, 136]


def positive(t):
    return min(61, max(0, 176-2*(t//2)))


def cap(t):
    return max(a for a in range(C+1) if t <= HEIGHTS[a])


def shifted_layer(m, w, x, t):
    """Arithmetic progressions after removing the forced value-slot factors."""
    q = min(t, x)
    reduced = max(0, m-(t-q))
    return rectangle(reduced, w, q)-(rectangle(reduced, w, q-1) if q else 0)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rank = source = slope = 0
    for t in range(V+1):
        rank += layer(M, W, positive(t), t)
        count = sum(i+j+a <= min(t, positive(t)) and a <= cap(t)
                    for i, j, a in triples(W))
        source += count*(M*A-D*t)
        slope += count*M
    other_source = sum(M*A-D*t for i, j, a in triples(W)
                       for t in range(i+j+a, min(V, HEIGHTS[a])+1)
                       if i+j+a <= positive(t))
    shifted_rank = sum(shifted_layer(M, W, positive(t), t) for t in range(V+1))
    prefix = rectangle(M, W, 115)
    tail = sum(layer(M, W, positive(t), t) for t in range(116, V+1))
    assert rank == shifted_rank == prefix+tail == 24198622
    assert prefix == 23840595 and tail == 358027
    assert source == other_source == 25983072539511525
    assert source-N*rank == 14944997 > 0
    assert slope == 86387392 and source-slope <= N*rank
    high = sum(moment(3, HEIGHTS[a]-a) for a in range(C))
    low = sum(moment(2, t) for t in range(V+1))
    charge = prod(Fraction(N-K+j, A-K+j) for j in range(1, 4))*high
    charge += prod(Fraction(N-K+j, A-K+j) for j in range(1, 3))*low
    num = (N-K+1)*(N-K+2)*((N-K+3)*high+(A-K+3)*low)
    den = (A-K+1)*(A-K+2)*(A-K+3)
    assert charge == Fraction(num, den)
    required = (num+den-1)//den
    assert high == 7032960566396313508138036837211965994
    assert low == 110193689455761384328406670
    assert required == 154091993169326039520852719833888982997 <= P//2**128
    assert all(positive(t+1) <= positive(t) for t in range(300))
    assert all(t <= HEIGHTS[a] for t in range(V+1) for a in range(cap(t)+1))
    # The omitted degree has zero rank; its charge and source are not both zero.
    assert layer(M, W, positive(141), 141) == 0
    # Independent small integer tests of the universal evaluator identity.
    for m in range(6):
        for w in range(7):
            for x in range(8):
                for t in range(8):
                    assert layer(m, w, x, t) == shifted_layer(m, w, x, t)
    assert N-A+1 == 345008792
    print(f'rank={rank}, source={source}, surplus={source-N*rank}, slope={slope}')
    print(f'highMoment={high}, lowMoment={low}, requiredBudget={required}')
    print(f'floor={N-A+1}, originalLeanGain={N-A+1-344871287}, flagGain={N-A+1-345006491}')
    print('Independent shifted rank, source, charge, and predecessor checks: PASS')


if __name__ == '__main__':
    main()
