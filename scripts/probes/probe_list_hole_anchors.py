#!/usr/bin/env python3
"""Anchors and scalar variations for simultaneous one-hole projections."""

from fractions import Fraction as F
from math import comb as C

from probe_list_physical_descent import ANCHOR_CAP
from probe_list_coupled_directions import B, PENCILS, line_bound, johnson


def check(ok):
    if not ok:
        raise ArithmeticError("one-hole estimate failed")


def charge(j, cutoff):
    b, k = C(34-j, 3), C(34-j, 2)
    price = F(C(255-j, 31-j), b*B)*(cutoff+F(188145, 3*b))
    for m in range(34, 144):
        cost = min(F(C(255-j, i-j), C(m-j, i-j))*((255-i)*(m-31)//den)
                   for i in range(j, 32)
                   if (den := (m-i)**2-(255-i)*(31-i)) > 0)
        a = F(m-31, 3)*(1+F(10*C(m-34, 2), k))
        price += max(0, 1-cutoff/a)*cost*F(C(m-j, 33-j), (34-j)*B)
    return price


def anchored():
    discard = F(257*C(128, 11)*C(234, 11), 12*B)
    check(discard < F(769, 10**6))
    prices = [charge(j, d) for j, d in enumerate([34, 36, 37])]
    for j, ceiling in enumerate([431946, 60491, 8264]):
        check(prices[j] < F(ceiling, 10**6))
    print("First absent", [float(p) for p in prices])
    for h in [200, 218]:
        total = discard
        bounds = []
        for j in range(3):
            price = prices[j]+F(C(h-j, 33-j), (34-j)*B)
            cap = {200: [443476, 62451, 8590], 218: [685000, 100000, 15000]}
            check(price < F(cap[h][j], 10**6))
            total += price
            bounds.append(1-total)
        print("Hard cutoff", h, "joint", [float(x) for x in bounds])
        if h == 200:
            check(bounds[0] > F(555, 1000) and bounds[1] > F(493, 1000))
        if h == 218:
            check(bounds[2] > F(164, 1000))
    check(C(253, 30)*1000 < 164*31*B)


def exceptional():
    rich = F(C(254, 30), 5456*B)*(1+F(188145, 3*5456))
    check(C(33, 3) == 5456 and rich < F(132, 10000))
    window = F(2*C(254, 35)+PENCILS*C(245, 26), C(222, 3)*B)

    def loss(i):
        return C(i, 3)+F(9, 11)*C(i, 2)*(222-i)

    check(all(2*loss(i) <= loss(i-1)+loss(i+1) for i in range(1, 43)))
    credit = 1-(5*loss(43)+loss(7))/C(222, 3)
    check(credit > F(596, 1000) and window/credit < F(1495, 10000))
    middle = 0
    for m in range(76, 153):
        q = min(val*C(254, j)//C(m, j) for j in range(30)
                if (val := line_bound(254-j, 30-j, m-j)) is not None)
        middle += q*(C(m, 31)//32)
    check(middle*10000 < 50*B)
    print("Rich, windows, medium", float(rich), float(window/credit), middle/B)
    return rich+window/credit+F(middle, B)


def population(m):
    return C(m, 31)//32


def large():
    # When there is no polynomial with >=143 hits.
    small = 0
    for l, u, z in [(153, 158, 90), (159, 166, 96), (167, 175, 105), (176, 181, 117)]:
        count = johnson(254, z, l)+johnson(254, 30, z+1)*(112//(l-142))
        small += count*population(u)
    check(3*182-508 >= 31 and 3*182-2*142 > 254)
    check(143+153-254 >= 31)
    # If no patch of size >=244 costs >.30B, all costs are below .301B.
    def cost(m):
        return min(population(m), 301*B//1000)

    no_rich = small+max([cost(m) for m in range(182, 255)]
                        + [cost(m)+cost(k) for m in range(182, 255)
                           for k in range(182, 255) if m+k <= 254+142])
    best = (0, 0)
    for a in range(143, 200):
        dp = [0]
        for i in range(1, 255-a):
            dp.append(max([dp[i-1]]+[cost(a+d)+dp[i-d]
                                     for d in range(2, i+1) if a+d >= 153]))
        best = max(best, (dp[-1], a))
    print("Without rich, with rich at", best[1], no_rich/B, best[0]/B)
    check(max(no_rich, best[0])*1000 < 310*B)
    check(population(243)*1000 < 301*B)
    check(C(254, 30)*100 < 2*C(32, 30)*B)
    check(100*C(254, 32) > 112*256*B and C(254, 30)*1000 < 12*496*B)
    check(2*C(254, 30)*1000 < 24*496*B)


def queries():
    k = C(32, 3)
    charge = 5*C(222, 2)+222+29*111+111*C(32, 2)
    price = F(C(254, 29)*(3*k+charge), 3*k*k*B)
    check(price < F(2035, 10**6) and 147*2035 < 300000)
    print("Per-query price / B", float(price))


def laurent():
    h = 2**22
    check(256*h*ANCHOR_CAP*10**6 < 3476*B)
    several = F(sum(C(7, i)*C(247, 31-i) for i in range(2, 8)), 30)
    total = 1+11*h*ANCHOR_CAP+F(7*256*255*ANCHOR_CAP, 224)+several
    check(1000*several < 284*B and 1000*total < 285*B)
    print("Seven defects, total / B", float(total/B))


if __name__ == "__main__":
    anchored()
    check(exceptional() < F(168, 1000))
    large()
    laurent()
    queries()
