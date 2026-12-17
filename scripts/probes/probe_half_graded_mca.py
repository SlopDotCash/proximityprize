#!/usr/bin/env python3
"""Exact independent replay of HalfGradedMca; no floating point or external packages.

The A-1 failure is for this fixed support and incidence cut only.
The rank theorem and operational interpretation are checked separately in Lean.
"""
from fractions import Fraction as Q
from math import prod

N = 2**30
K = N//2
D = K-1
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P//2**128
A, M, W, V, H, CUT = 739673896, 42, 17, 57, 1357, 546290274


def below(t, bound):
    q = min(bound, 2*t+1)
    return (q-q//2)*(q//2+1)-max(q-t, 0)*max(q-t-1, 0)//2


def rank_profile():
    ranks = []
    for t in range(V+1):
        pairs = [(a,b) for b in range(t+1) for a in range(t-b+1)]
        row = direct = 0
        for z in range(W+M):
            lo, hi = max(W-z-t, 0), max(W+M-z-t, 0)
            r = below(t, hi)-below(t, lo)
            c = below(t, W+1)-below(t, max(W-z, 0))
            row += min(r,c)
            r_direct = sum(lo <= a+2*b < hi for a,b in pairs)
            c_direct = sum(max(W-z, 0) <= a+2*b <= W for a,b in pairs)
            assert (r,c) == (r_direct,c_direct)
            direct += min(r_direct,c_direct)
        assert row == direct
        ranks.append(row)
    return ranks


def source_counts(agreement):
    total = moment = literal = literal_moment = 0
    for b in range(W//2+1):
        for t in range(V+1):
            q = min(t-b, W-2*b)+1 if b <= t else 0
            count = q*(M*agreement-D*t+2*b)+q*(q-1)//2
            total += count
            moment += t*count
            for a in range(q):
                width = M*agreement-D*t+a+2*b
                assert width > 0
                x = width-1
                y0 = t-a-b
                assert x+D*y0+(D-1)*a+(D-2)*b == M*agreement-1
                literal += width
                literal_moment += t*width
    assert (total,moment) == (literal,literal_moment)
    return total,moment


def charges(agreement, height):
    def incidence(t,r):
        return prod(Q(N-K+j+1,t-K+j+1) for j in range(r))
    factor = Q(N-CUT+1,agreement-CUT+1)*incidence(agreement,2)
    c3 = height*factor
    c2 = 3*(1+2*K*height)*factor+(N-CUT)*incidence(CUT,2)
    low = max((height*(2*K)**(j+1)+(j+1)*(1+2*K*height)*(2*K)**j)
              *Q(N-CUT+1,agreement-CUT+1)*incidence(agreement,j)
              +(N-CUT)*(2*K)**j*incidence(CUT,j) for j in range(2))
    return tuple(-(-x.numerator//x.denominator) for x in (c3,c2,low))


def payment(height,coeff):
    c3,c2,low = coeff
    return height+sum(c3*(1+2*K*(V-j-1))**3+c2*(V-j)*(1+2*K*(V-j-1))**2
                      for j in range(W//2))+low*sum(t*t for t in range(V+1))


def main():
    for t in range(24):
        for bound in range(2*t+5):
            assert below(t,bound) == sum(a+2*b < bound for b in range(t+1)
                                        for a in range(t-b+1))
    assert D*V <= M*A and V <= H
    ranks = rank_profile()
    rank, row_moment = sum(ranks), sum(t*r for t,r in enumerate(ranks))
    assert (rank,row_moment) == (56110,1132094)
    columns, moment = source_counts(A)
    assert columns == 60430620324435
    rows = N*((H+1)*rank-row_moment)
    slots = (H+1)*columns-moment
    assert (rows,slots,slots-rows) == (80600737108721664,80600737278769449,170047785)
    assert H*(columns-N*rank)-moment+N*row_moment <= 0
    coeff = charges(A,H)
    assert coeff == (25938,85265108669836,33921318956233571261591)
    paid = payment(H,coeff)
    assert paid == 154004538116636977346293002320919134560 <= BUDGET
    old_columns, old_moment = source_counts(A-1)
    old_h = max(V,(old_moment-N*row_moment)//(old_columns-N*rank))
    old_paid = payment(old_h,charges(A-1,old_h))
    assert (old_h,old_paid) == (1358,154116137134065992064342562307830370385)
    assert old_paid > BUDGET
    assert N-A == 334067928 == 332964310+1103618
    print(f"safe={N-A}; first_failure_floor={N-A+1}; gain=1103618")
    print(f"source_slots={slots}; row_slots={rows}; surplus={slots-rows}")
    print(f"coefficients={coeff}; charge={paid}; slack={BUDGET-paid}")
    print(f"fixed-profile A-1: H={old_h}; charge={old_paid} > budget")
    print("PASS: exact arithmetic, literal jet slices, strict boundary checks")

if __name__ == '__main__':
    main()
