#!/usr/bin/env python3
"""Exact checks for the coupling of direction partitions on 254 to 256 sites."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb as C

B = 154095187621958656428822154526901524485
PENCILS = 13554688 // 6  # probe_list_fibre_directions.py
CASES = ((254, 227, 75), (255, 223, 50), (256, 211, 13))


def check(condition):
    if not condition:
        raise ArithmeticError("coupled direction bound failed")


def line_bound(n, k, t):
    """Minimum of some admissible bounds. No optimality is required."""
    values = []
    for r in range(1, 65):
        d = r*t - 1
        b = d//k
        a = (d+1)*(b+1) - k*b*(b+1)//2
        cost = n*r*(r+1)//2
        if a <= cost:
            continue
        check(1 <= k < t <= n and r <= b and d < 2**254)
        jets = n * (b*r*(r+1)//2 - (r**3-r)//6)
        length = jets//(a-cost)
        check(a*(length+1) > cost*(length+1)+jets)
        values.append(b*max((4*k+2)*length, n))
    return min(values, default=None)


@lru_cache(None)
def population(n, m):
    counts = []
    for j in range(31):
        pairs = line_bound(n-j, 31-j, m-j)
        if pairs is not None:
            counts.append(pairs*C(n, j)//C(m, j))
    return min(counts)*(C(m, 32)//33)


def penalties(n):
    prices = [F(0)]
    for i in range(1, 17):
        loss = max(0, F(1, 3) - F(2, i+1))
        prices.append(max(F(0), (loss-2*i*prices[-1])/(33-2*i)))
        check((33-2*i)*prices[i] + 2*i*prices[i-1] >= loss)

    def total(k):
        # 32-shadows containing exactly j matching pairs.
        cost, count = 0, 0
        for j in range(17):
            ways = C(k, j)*sum(C(k-j, y)*2**y*C(n-2*k, 32-2*j-y)
                               for y in range(33-2*j))
            count += ways
            # Of the 32 sites at least 32-(n-2k) belong to matching edges.
            exterior = min((n-33)//2, k-32+j+(n-2*k))
            cost += ways*prices[j]*exterior
        check(count == C(n, 32))
        return cost

    return (n-35)*sum(num*max(total(k) for k in range(size+n-256, min(size, n//2)+1))
                      for size, num in [(127, 128), (128, 129)])


def window_budget(n):
    unit = C(n-33, 3)
    cap = 2*C(n, 36) + PENCILS*C(n-9, 27)
    penalty = penalties(n)
    check(penalty < F(14, 1000)*B*unit)
    for r in range(34, n-2):
        check(F(2*33, 45*34)*C(r, 33)*C(n-r, 3) > unit)
    return (cap+penalty)/unit


@lru_cache(None)
def loss(n, s):
    t = n-33
    return (C(s, 3)+F(2, 3)*C(s, 2)*(t-s))/C(t, 3)


def coupled(n, windows):
    t = n-33
    x = F(2*t-57, 6*C(t, 3))
    z = F(786-2*t, 6*C(t, 3))
    mu = 38*x/2602
    coeff = 1-z*t-mu*(386760-t)
    check(0 < coeff < 1 and x > 0)
    diagonal = mu*(F(1320*(2*t-293)*C(n, 31), 528) + 21120*B)
    excess = 0
    for s in range(1, 120):
        check(loss(n, s) <= s*(z+x*s))
        if s > 38:
            price = loss(n, s)-s*(z+38*x)+mu*(s+1320)*(s-38)
            excess += max(price, 0)*population(n, 33+s)
    total = (windows+diagonal+excess)/coeff + 1
    print("Window, corrections, excess, remaining list / B",
          *(round(float(v/B), 9) for v in [windows, diagonal, excess, total]))
    return total


def johnson(n, z, t):
    check(t*t > n*z)
    return n*(t-z)//(t*t-n*z)


def no_rich(n, target, price):
    # No polynomial with >=144 hits. Count classes, then charge their messages.
    total = 0
    for l, u, z in [(153, 158, 90), (159, 166, 96), (167, 175, 105), (176, 181, 117)]:
        count = johnson(n, z, l) + johnson(n, 31, z+1)*((n-143)//(l-143))
        total += count*(C(u, 32)//33)

    def cost(m):
        return min(C(m, 32)//33, price) if m >= target else C(m, 32)//33
    check(3*182-2*n >= 32 and 3*182-2*143 > n)
    single = max(cost(m) for m in range(182, n+1))
    pair = max(cost(m)+cost(j) for m in range(182, n+1) for j in range(182, n+1)
               if m+j <= n+143)
    return total + max(single, pair)


def nonlinear(n, a, windows):
    """Non-scalar differences from a polynomial with a agreements."""
    lo = max(0, 33+a-n)
    if lo > 30:
        return windows + 1
    # Convexity of the loss on all feasible direction sizes.
    m = n-a-2
    check(m >= 1)
    for i in range(1, m):
        check(2*loss(n, i) <= loss(n, i-1)+loss(n, i+1))

    def credit(j):
        r, b = divmod(a-31, 31-j)
        return 1-loss(n, m)-r*loss(n, 31-j)-loss(n, b)

    def capacity(j):
        bounds = [C(a, j)*C(n-a, 32-j)//(33-j)]
        if j:
            bounds.append(C(a, j-1)*C(n-a, 33-j)//j)
        return min(bounds)
    check(all(0 < credit(j) <= 1 for j in range(lo, 31)))
    return min((windows + sum(max(0, credit(i)-credit(j))*capacity(j)
                              for j in range(lo, 31)))/credit(i)
               for i in range(lo, 31)) + 1


def scalar(n, a, target, price):
    # Distinct lines through the common polynomial use disjoint sets of extras.
    cap = [0, 0]
    for d in range(2, n-a+1):
        m = a+d
        count = min(C(m, 32)//33, (C(m, 32)-C(a, 32)-d*C(a, 31))//31)
        cap.append(min(count, price) if m >= target else count)
    result = [0]
    for i in range(1, n-a+1):
        result.append(max(result[i-d]+cap[d] for d in range(1, i+1)))
    return result[-1]


def calculate(n, target, per_mille):
    print("Labels, support, minimum share in thousandths", n, target, per_mille)
    price = B*per_mille//1000
    windows = window_budget(n)
    cutoff = coupled(n, windows)
    rest = no_rich(n, target, price)
    print("Without a rich polynomial, total / B", float((cutoff+rest)/B))
    # Rounded-up bounds displayed in the manuscript, in millionths of B.
    bounds = {254: (561216, 741888, 904557, 988476),
              255: (643865, 847207, 936629, 983032),
              256: (738508, 967599, 983915, 995008)}
    w_lim, c_lim, small_lim, rich_lim = bounds[n]
    check(windows*10**6 < w_lim*B and cutoff*10**6 < c_lim*B)
    check((cutoff+rest)*10**6 < small_lim*B < 10**6*B)
    worst, size = max((min(cutoff, nonlinear(n, a, windows)) + scalar(n, a, target, price), a)
                      for a in range(144, n+1))
    print("With a rich polynomial, total / B", float(worst/B), "at", size)
    check(worst*10**6 < rich_lim*B < 10**6*B)


if __name__ == "__main__":
    from probe_list_exchange_cycles import shadow
    shadow()
    check(111*(F(5431, 30) + F(63, 10)) < 21120)
    check(C(240, 33) > 256*B)
    check(F(2*38**2 + 5*37**2 + 37*5**2, 38) == 280+F(9, 19))
    for case in CASES:
        calculate(*case)
