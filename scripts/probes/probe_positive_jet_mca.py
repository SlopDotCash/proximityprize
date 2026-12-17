#!/usr/bin/env python3
"""Exact independent replay of PositiveJetMca and its counting boundaries.

Integer/Fraction arithmetic only. No field matrices or numerical rank tests
are used as proof. The Lean production theorem supplies the unconditional
statement. Adjacent-cutoff tests concern these fixed profiles only.
"""
from fractions import Fraction
from itertools import product
from math import prod

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128

# rate, agreement, m, W, incidence cut, positive first-jet caps, total caps,
# H, source dimension, rank bound, scalar surplus, exceptional-set bound
PROFILES = [
    (2, 739388604, 45, 19, 547048257, [19, 17, 15, 13, 11, 8, 6, 4, 2], [61, 61, 61, 61, 61, 61, 61, 61, 61], 1082, 79207952074946, 73469, 129927705, 153979634564833259265654943855967300841),
    (4, 497436347, 41, 26, 281424558, [26, 24, 22, 20, 18, 15, 13, 11, 9, 6, 4, 2], [75, 75, 75, 75, 75, 75, 75, 75, 74, 74, 74, 74], 1477, 99938685530112, 92484, 529849184, 154067850354435703004121395657782278743),
    (8, 334462783, 40, 33, 146250208, [32, 30, 28, 25, 23, 21, 18, 16, 14, 11, 9, 6, 3], [98, 98, 98, 98, 98, 98, 98, 98, 98, 97, 97, 97, 97], 1938, 120853639483199, 111569, 990911832, 154070448288145957162530026983609538031),
    (16, 225833878, 39, 39, 77401883, [39, 36, 34, 32, 29, 27, 25, 22, 20, 17, 15, 12, 10, 7, 4], [129, 129, 129, 129, 129, 129, 129, 129, 128, 128, 128, 127, 127, 127, 127], 2296, 149010669239601, 137144, 2060742589, 154069917882212464916208359146915765034),
]


def below(t, bound):
    s = min(bound, 2*t+1)
    return (s-s//2)*(s//2+1)-max(s-t,0)*max(s-t-1,0)//2


def shaped_count(fs, t, lo, hi):
    return sum(max(min(min(t-b,f)+1, max(hi-2*b,0))-max(lo-2*b,0),0)
               for b,f in enumerate(fs) if b <= t)


def charges(k,a,h,cut):
    q = Fraction
    factor = q(N-cut+1,a-cut+1)*q((N-k+1)*(N-k+2),(a-k+1)*(a-k+2))
    high3 = h*factor
    high2 = 3*(1+2*k*h)*factor+q((N-cut)*(N-k+1)*(N-k+2),(cut-k+1)*(cut-k+2))
    units = []
    for order in range(2):
        def inc(threshold):
            return prod(q(N-k+j+1,threshold-k+j+1) for j in range(order))
        units.append((h*(2*k)**(order+1)+(order+1)*(1+2*k*h)*(2*k)**order)
                     *q(N-cut+1,a-cut+1)*inc(a)+(N-cut)*(2*k)**order*inc(cut))
    return tuple(-(-x.numerator//x.denominator) for x in (high3,high2,max(units)))


def evaluate(rate,a,m,w,cut,fs,caps):
    k = N//rate
    d = k-1
    assert len(fs) == len(caps)
    assert all(x >= y for x,y in zip(caps,caps[1:]))
    assert all(f+2*b <= w and d*caps[b] <= m*a for b,f in enumerate(fs))
    # Direct summation of each positive-jet monomial and its exact location slots.
    dim = moment = closed = closed_moment = 0
    for b,f in enumerate(fs):
        for t in range(caps[b]+1):
            q = min(t-b,f)+1 if b <= t else 0
            group = q*(m*a-d*t+2*b)+q*(q-1)//2
            closed += group
            closed_moment += t*group
            for first in range(q):
                count = m*a+first+2*b-d*t
                assert count > 0
                # Last retained location degree is exactly weight m*a-1.
                assert count-1+d*(t-first-b)+(d-1)*first+(d-2)*b == m*a-1
                dim += count
                moment += t*count
    assert (dim,moment) == (closed,closed_moment)
    grades = []
    positive = [(first,b) for b,f in enumerate(fs) for first in range(f+1)]
    for t in range(caps[0]+1):
        rank = 0
        for z in range(w+m):
            rows = below(t,max(w+m-z-t,0))-below(t,max(w-z-t,0))
            cols = shaped_count(fs,t,max(w-z,0),w+1)
            direct = sum(first+b <= t and max(w-z,0) <= first+2*b < w+1
                         for first,b in positive)
            assert cols == direct
            rank += min(rows,cols)
        grades.append(rank)
    rank = sum(grades)
    row_moment = sum(t*r for t,r in enumerate(grades))
    assert dim > N*rank
    h = max(caps[0],(moment-N*row_moment)//(dim-N*rank))
    surplus = (h+1)*(dim-N*rank)-moment+N*row_moment
    assert surplus > 0
    assert h*(dim-N*rank)-moment+N*row_moment <= 0
    c3,c2,low = charges(k,a,h,cut)
    cost = h+low*sum(t*t for t in range(caps[0]+1))
    for i,cap in enumerate(caps[:-1]):
        t = max(cap-i,0)
        jet = 1+2*k*max(t-1,0)
        cost += c3*jet**3+c2*t*jet**2
    return h,dim,rank,surplus,cost


def boundaries():
    # Nonmonotone positive shapes, empty total slices, and reversed intervals.
    for fs in [[],[0],[3],[0,3],[3,0,2],[0,0,0]]:
        support = [(a,b) for b,f in enumerate(fs) for a in range(f+1)]
        for t,lo,hi in product(range(7),range(10),range(10)):
            brute = sum(a+b <= t and lo <= a+2*b < hi for a,b in support)
            assert shaped_count(fs,t,lo,hi) == brute
    for t in range(15):
        for bound in range(2*t+5):
            assert below(t,bound) == sum(a+2*b < bound
                                        for b in range(t+1) for a in range(t-b+1))


def main():
    boundaries()
    old = [334067928,575795696,738374265,846719714]
    for i,p in enumerate(PROFILES):
        rate,a,m,w,cut,fs,caps,*expected = p
        result = evaluate(rate,a,m,w,cut,fs,caps)
        assert result == tuple(expected)
        assert result[-1] <= BUDGET
        lower_charge = charges(N//rate, a, result[0], cut)[2] * sum(t*t for t in range(caps[0]+1))
        assert 10**9 * lower_charge < BUDGET
        previous = evaluate(rate,a-1,m,w,cut,fs,caps)
        assert previous[-1] > BUDGET
        print(f'rate=1/{rate} safe={N-a} floor={N-a+1} gain={N-a-old[i]}')
        print(f'  H, dimension, rank, surplus, charge = {result}')
        print(f'  budget_slack={BUDGET-result[-1]}; fixed-profile A-1 charge={previous[-1]}')
    print('PASS: four exact profiles, literal counts, boundary cases, adjacent-cutoff tests')


if __name__ == '__main__':
    main()
