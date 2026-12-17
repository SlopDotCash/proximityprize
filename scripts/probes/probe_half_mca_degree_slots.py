#!/usr/bin/env python3
"""Exact certificate replay for HalfMcaDegreeSlots.lean.

The default run independently compares direct summation with polynomial
finite-difference summation, then checks the surplus and BLS exception budget.
No floating-point arithmetic is used. --search replays the bounded integer
search; it makes no assertion of global optimality. Python 3 standard library.
"""
import argparse
from fractions import Fraction as Q
from math import comb
N=2**30; K=N//2; D=K-1
B=154095187621958656428822154526901524485

def psum(f,a,b,step=1):
    if b<a:return 0
    count=(b-a)//step+1
    vals=[f(a+step*i) for i in range(4)]
    ans=0
    for j in range(4):
        ans+=vals[0]*comb(count,j+1)
        vals=[v-u for u,v in zip(vals,vals[1:])]
    return ans

def moments(m,M,v):
    assert 2*M<m and M<=v
    row=[]; col=[]; co=[]
    for pow in (0,1):
        r=psum(lambda t:(t+1)*(m-t)*t**pow,0,min(M,v))
        r+=psum(lambda t:(M+1)*(m-t)*t**pow,M+1,min(m-M-1,v))
        lo=m-M; hi=min(m+M,v)
        for a in (lo,lo+1):
            r+=psum(lambda t:((m-t+M+1)**2//4)*t**pow,a,hi,2)
        row.append(N*r)
        col.append(psum(lambda t:(t+1)*t**pow,0,M)+psum(lambda t:(M+1)*t**pow,M+1,v))
        co.append(psum(lambda t:((t+1)*(-D*t)+t*(t+1)//2)*t**pow,0,M)+psum(lambda t:((M+1)*(-D*t)+M*(M+1)//2)*t**pow,M+1,v))
    return row,col,co

def charge(A,v,M,H):
    th=Q(N-K,A-K); f=v*(2*M+1); g=H*(2*M+1)
    return (2*f-1)*g+th*(g+f+4*K*f*g)+N*f+(48*K*K*H+16*K)*th**2*v*M+8*K*N*th*v*M

def evaluate(A,m,M,v):
    if D*v>m*A:return None
    row,col,co=moments(m,M,v)
    delta=m*A*col[0]+co[0]-row[0]
    moment=m*A*col[1]+co[1]-row[1]
    if delta<=0:return None
    H=max(v,moment//delta)
    return charge(A,v,M,H),H,delta*(H+1)-moment

def cutoff(m,M,v):
    lo=max(K+1,(D*v+m-1)//m); hi=741000000
    while lo<hi:
        A=(lo+hi)//2
        ev=evaluate(A,m,M,v)
        if ev is not None and ev[0]<=B:hi=A
        else:lo=A+1
    return lo, m,M,v,evaluate(lo,m,M,v)


PROFILE = (740777514, 51944, 16107, 71672, 1390811768)


def direct(A, m, M, v):
    rows, columns = [0, 0], [0, 0]
    for t in range(v + 1):
        length = max(0, m - max(0, t - M))
        width = min(t, M) + 1
        rank = (width * (length + 1 - width) if 2 * width <= length + 1
                else (length + 1) ** 2 // 4)
        # Sum the arithmetic progression in the location-degree bound.
        source = width * (m * A - D * t) + width * (width - 1) // 2
        for power in (0, 1):
            rows[power] += N * rank * t**power
            columns[power] += source * t**power
    return rows, columns


def verify():
    # Direct nested source enumeration at small parameters, independent of the
    # production search and of the arithmetic-progression shortcut.
    for m in range(3, 20):
        for M in range(1, (m - 1) // 2 + 1):
            v = m * 740777514 // D
            rows, coeff, const = moments(m, M, v)
            rr, cc = direct(740777514, m, M, v)
            assert rows == rr
            assert cc == [m * 740777514 * coeff[p] + const[p] for p in (0, 1)]
            for t in range(v + 1):
                w = min(t, M) + 1
                nested = sum(m * 740777514 + b - D * t for b in range(w))
                assert nested == w * (m * 740777514 - D * t) + w * (w - 1) // 2
    A, m, M, v, H = PROFILE
    rows, coeff, const = moments(m, M, v)
    rr, cc = direct(A, m, M, v)
    assert rows == rr
    assert cc == [m * A * coeff[p] + const[p] for p in (0, 1)]
    surplus = (cc[0] - rr[0]) * (H + 1) - (cc[1] - rr[1])
    assert surplus == 61775447661395851
    assert (cc[0] - rr[0]) * H <= cc[1] - rr[1]  # least height for these caps
    bound = charge(A, v, M, H)
    assert bound <= B
    assert N - A == 332964310
    # Restore the coarse location bound used in ExactHalfSlots. Its least
    # passing height exceeds the BLS budget for this same profile.
    refund = [psum(lambda t: ((t+1)*t+t*(t+1)//2)*t**p, 0, M)
              + psum(lambda t: ((M+1)*t+M*(M+1)//2)*t**p, M+1, v)
              for p in (0, 1)]
    old_delta = cc[0] - rr[0] - refund[0]
    old_moment = cc[1] - rr[1] - refund[1]
    old_height = old_moment // old_delta
    assert old_height == 1391782880
    assert charge(A, v, M, old_height) > B
    # One fewer agreement fails at every height for this fixed (m,M,v):
    # its minimum passing height already exceeds the increasing charge budget.
    previous = evaluate(A-1, m, M, v)
    assert previous is not None and previous[0] > B
    print('profile (A,m,M,v,H):', PROFILE)
    print('safe errors:', N-A, '; first-failure floor:', N-A+1)
    print('scalar surplus:', surplus)
    print('exception upper charge:', bound)
    print('BLS integer budget:', B)
    print('coarse-slot minimum height:', old_height, '(over budget)')
    print('direct sums, finite differences, strictness, and boundary control: PASS')


def search():
    A = PROFILE[0]
    best = None
    tested = 0
    for m in range(50000, 53001):
        for M in range(m*15938//51400-2, m*15938//51400+3):
            v = m*A//D
            for cap in range(v-2, v+1):
                tested += 1
                result = evaluate(A, m, M, cap)
                if result and (best is None or result[0] < best[0]):
                    best = (*result, m, M, cap)
    assert best[1:] == (1390811768, 61775447661395851, 51944, 16107, 71672)
    print('bounded integer search:', tested, 'profiles; best:', best)
    print('Scope: only the displayed integer range, not a method-wide optimum.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search', action='store_true')
    args = parser.parse_args()
    verify()
    if args.search:
        search()
