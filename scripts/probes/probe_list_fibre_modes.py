#!/usr/bin/env python3
"""Exact arithmetic for the modal overlap and rational line tests."""

from fractions import Fraction as F
from math import comb, isqrt

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // (1 << 128)
N = 1 << 30


def check(condition):
    if not condition:
        raise ArithmeticError("fibre mode bound failed")


def bound(labels, rate, hits):
    m, h = labels // rate, N // labels
    t = F(hits, h)
    # Discrete supporting line at r, r+1 of a -> binom(a,m).
    r = m-1
    while comb(r+1, m)*B <= comb(labels, m):
        r += 1
    u = r + (F(comb(labels, m), B)-comb(r, m))/comb(r, m-1)
    check(r <= u < r+1)
    # Independent check by evaluating the supporting line at every integer.
    for a in range(labels+1):
        check(comb(r, m)+(a-r)*comb(r, m-1) <= comb(a, m))
    check(u < t < labels)
    slope = (t-u)/(labels-u)
    check(0 < slope < 1)
    lower = h*(2*slope*t-labels*slope**2-(2*slope-slope**2)*u)
    check(lower == h*(t-u)**2/(labels-u))
    return lower


def rank_caps(m, hits, r, joint, nested=False, blocks=None):
    """Integer bounds, index j equals the ordinary affine dimension."""
    h = N//128
    def cap(j):
        u = (j-1)//r
        c = (m-u)*h-1
        return c if blocks is None else blocks*c//(blocks-u)

    prices = [1]
    for j in range(1,r*m+1):
        a = cap(j)
        first = prices[-1]
        check(0 <= a < hits)
        price = first*(N-a)//(hits-a)
        if joint and r >= 2 and j > 1 and (j-1)%r == 0:
            w = cap(j-r)
            check(w == cap(j-1) == cap(j-r))
            b = a+(w-a)//r
            second = prices[-2]
            q = min(first,second*(N-b)//(hits-b))
            if nested:
                check(r == 3)
                z = b+(w-b)//2
                ordinary = min(second,prices[-3]*(N-z)//(hits-z))
                check(prices[-3] <= ordinary <= second)
                q = max(second,min(q,((w-b)*second+(N-w)*ordinary)//(hits-b)))
            check(a <= b <= w < hits and second <= q <= first)
            price = min(price, ((w-a)*first+(N-w)*q)//(hits-a))
        prices.append(max(first,price))
    return prices


def main():
    small = 3*N+1
    check(all(small % q for q in range(2,isqrt(small)+1)))
    witness = (1 << 21)*comb(510,33)//(512*small)
    check(witness == 11375728814252214872275636109849077826523498156 and witness > B)
    print("Smaller prime, fixed BLS cap. Rank-four witness:",witness)
    for rate, quarters, expected, max_line in (
        (2,262,711119,15967430694618721910757058517587034500),
        (4,133,437807,1182245537201824533345979819440),
        (8,68,296941,93343021201262177400),
        (16,34,155986,2859405304800),
    ):
        h = N//128
        hits = quarters*h//4
        m = 128//rate
        line = max(comb(128,m-e)*h//(hits-m*h+1) for e in range(m))
        check(line < max_line < B)
        check(comb(128,m)*h//(hits-m*h) == max_line)
        lower = bound(128,rate,hits)
        check(expected < lower < expected+1)
        print(f"Rate 1/{rate}. At least {hits} hits, mean overlap > {expected}.")
        print(f"  Line cap {line} including the strict common-zero saving.")
        if rate in (8,16):
            fine = bound(256,rate,hits)
            print(f"  At 256 labels the mean overlap exceeds {int(fine)}.")
        for rank in (2,3,4):
            prices = rank_caps(m,hits,rank,True)
            cutoff = max(i for i,price in enumerate(prices) if price <= B)
            print(f"  Rational rank {rank}: safe through dimension {cutoff}.")
            if rank == 3 and m == 8:
                plain = rank_caps(m,hits,rank,False)
                check(prices[-1] == 46544348388964008076884190342279993165)
                check(1000*prices[-1] < 303*B and plain[-1] > B)
                print("  Before grouping:",plain[-1],"After:",prices[-1])
                nested = rank_caps(m,hits,rank,True,True)
                check(nested[-1] == 16072218845821514122178939817681527922)
                check(nested[-1]*9 < B)
                check(rank_caps(m,69546231,rank,True,True)[-1] <= B)
                check(rank_caps(m,69546230,rank,True,True)[-1] > B)
                print("  With two successive groupings:",nested[-1])
                loose = rank_caps(m,hits,rank,True,True,blocks=36)
                check(loose[-1] == 149570470473784936339248817339964152271)
                check(loose[-1] < B < rank_caps(m,hits,rank,True,True,blocks=35)[-1])
                print("  With 36 disjoint low-rank blocks:",loose[-1])


if __name__ == "__main__":
    main()
