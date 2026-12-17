#!/usr/bin/env python3
"""Exact physical list rigidity comparisons for n=8k, t=9k/4."""

from fractions import Fraction as Q
from math import prod

import probe_third_order_lists as jets


def check(ok):
    if not ok:
        raise ArithmeticError("surface interpolation bound failed")


K = 2**27
N = 8*K
T = 9*K//4
S = 10000


def plane():
    check(sum((j+1)*(4*T-K*j) for j in range(9)) == 165*K > 20*N)
    check(8*(8+22500) < 2**123)
    m = 2**126+1
    check(m*(m-1)//2+2 < 2**254)
    check(8*2**123 == 2**126)
    # Conic discriminant. Check the affine inequality at T=2 and its slope.
    check((S*9//4-9)**2 > Q(3, 2)*S*(S+1))
    check(2*(S*9//4-9)**2 > 9*S*(S+1))
    for a, b, c, upper in [(3, Q(33, 10), 2900, 101000000),
                            (Q(33, 10), 5, 1500, 148000000),
                            (5, 9, 1000, 197000000)]:
        charges = [m*max(0, S-c*(m-1))*(max(0, S-c*(m-1))+1) for m in range(9)]
        check(max(charges) <= upper)
        u, v = 22500+c, c+1
        check(v*b < u and v*(a+2*b) <= 2*u)
        margins = [z*(u-v*z)**2 - 8*upper for z in [a, b]]
        check(min(margins) > 0)
        print("T in", a, b, "cost slope", c, "maximum charge", max(charges),
              "normalized margin at least", min(margins))


def ceil_ratio(a, b):
    return (a+b-1)//b


def uniform(numerator, denominator, m, W):
    # For K <= d <= 1.03 K use message cap ceil(u*d) and length ceil(v*d).
    u, v = Q(numerator, 100), Q(denominator, 100)
    top = K*103//100
    j = int(Q(9*m, 4)/u)
    check(Q(9*m, 4)+Q(m, K) <= (u-Q(1, K))*(j+1))
    check(j <= 255 and W+m < 170)
    rank = jets.fastBlock(m, W, j)
    source = sum(jets.fastBelow3(i, W+1)*max(0, Q(9*m, 4)-u*i) for i in range(j+1))
    surplus = source-(v+Q(1, K))*rank
    check(surplus > 0)
    ratio = (v-u+Q(3, K))/(Q(9, 4)-u-Q(1, K))
    cap = ratio**3*jets.stageSum(ceil_ratio(numerator*top, 100), j)
    check(cap < 2**123)
    print("Uniform", u, v, "vjet", j, "rank", rank, "source/d at least", source,
          "normalized surplus >", int(surplus), "cap / 2^126 in ppm <",
          int(1_000_000*cap/2**126)+1)


def line():
    for lower, upper, m, W in [(0, 1, 54, 52), (1, 5, 46, 44),
                               (5, 15, 46, 44), (15, 100, 46, 44)]:
        uniform(100-lower, 800 if lower == 15 else 675+upper, m, W)
        k = ceil_ratio((100-lower)*K, 100)
        n = N if lower == 15 else N-T+K+ceil_ratio(upper*K, 100)
        v = (m*T-1)//(k-1)
        r = jets.fastBlock(m, W, v)
        source = jets.fastSource(k-1, m*T, W, v)
        check(k <= T <= n <= N and v <= 255 and W+m < 170)
        check(source > n*r and m*T <= (v+1)*(k-1))
        check(r == jets.blockBudget(m, W, v))
        check(source == jets.sourceBudget(k-1, m*T, W, v))
        bound = prod(Q(n-k+i, T-k+i) for i in [1, 2, 3])*jets.stageSum(k, v)
        check(bound < 2**123)
        print("100b/K in", lower, upper, "n k m W v", n, k, m, W, v, "rank", r,
              "source", source, "surplus", source-n*r, "cap times 1000 / 2^126 <",
              1+int(1000*bound/2**126))


if __name__ == "__main__":
    plane()
    line()
    for t in [307800000, 309000000, 310672157]:
        enlarged = min(4*t//9, K*103//100)
        print("t", t, "enlarged dimension", enlarged, "degree gap", 1+enlarged-K)
        check(4*t >= 9*enlarged and enlarged > K)
