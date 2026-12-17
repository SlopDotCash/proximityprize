#!/usr/bin/env python3
"""Uniform character and sample estimates for two different Laurent levels."""

from fractions import Fraction as Q
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from probe_list_exchange_cycles import shadow_price, shadow_tables
from probe_list_product_samples import B, U33, coeff, johnson, require

SCALE = 10**10
K = 14000


def upper_root(a, d=2):
    require(a >= 0)
    target = Q(a)*SCALE**d
    lo, hi = -1, 1
    while hi**d < target:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**d < target:
            lo = mid
        else:
            hi = mid
    return Q(hi, SCALE)


def moments():
    n = 254
    e2 = Q(1, n)
    e4 = Q(521, 10**7)
    e6 = Q(116, 10**8)
    require((2*upper_root(49000)+upper_root(2*n))**2 <= n**4*e4)
    triple = 6*upper_root(7031500) + 3*n*n*upper_root(2, 4)*upper_root(e4) + 2*upper_root(3*n)
    require(triple**2 <= n**6*e6)
    return [Q(1), Q(0), e2, upper_root(e2*e4), e4, upper_root(e4*e6), e6]


def majorant():
    # Interpolate the even polynomial at six positive nodes with tangency.
    # Verification only uses the exact division and positivity at the end.
    nodes = [Q(i, 10000) for i in (9914, 9239, 7934, 6088, 3827, 1305)]
    matrix = []
    d = 2*len(nodes)
    for t in nodes:
        matrix.append([t**(2*j) for j in range(d)]+[2*t])
        matrix.append([2*j*t**(2*j-1) for j in range(d)]+[Q(2)])
    for j in range(d):
        matrix[j] = [a/matrix[j][j] for a in matrix[j]]
        for i in range(d):
            if i != j:
                matrix[i] = [x-matrix[i][j]*y for x, y in zip(matrix[i], matrix[j])]
    co = [a[-1] for a in matrix]
    poly = [Q(0)]*(2*d-1)
    poly[::2] = co
    poly[1] = Q(-2)
    for t in nodes:
        for _ in range(2):
            for i in range(len(poly)-1, 0, -1):
                poly[i-1] += poly[i]*t
            require(poly[0] == 0)
            poly = poly[1:]
    require(min(poly) >= 0)
    # t is the absolute value of cos(phi/2). Entries after the first
    # are coefficients of each exponential, not of their sum times 1/2.
    return [sum(co[j]*comb(2*j, j-i)/4**j for j in range(i, d)) for i in range(d)]


def central(values, k):
    weights = {0: Q(1)}
    for _ in range(k):
        result = {}
        for x, w in weights.items():
            for i, v in enumerate(values, 1):
                for j in (x+i, x-i):
                    result[j] = result.get(j, 0)+w*v
        weights = result
    return weights[0]


def kernel():
    m = moments()
    a, *c = majorant()
    cut = Q(161, 100)
    x = cut**2/2-1
    require(0 < a < cut and 0 < x < Q(6, 11))
    require(((1+x)/2)**17 <= x**6)
    charges = [Q(1), Q(0)]
    for k in range(2, 7):
        powers = [abs(v)*upper_root(i, k) for i, v in enumerate(c, 1)]
        charges.append(central(powers, k)*m[k])
    small = sum(comb(34, j)*a**(34-j)*charges[j] for j in range(6))
    medium = sum(comb(34, j)*a**(34-j)*(cut-a)**(j-6) for j in range(6, 35))*charges[6]
    high = 2**34*Q(5, 32)*m[6]
    require(small+medium+high < K)
    print("Low powers, remainder and large bias, each rounded up",
          *(1+int(t) for t in (small, medium, high)))


def grid_moment():
    def single(d):
        return sum(Q(comb(17, i)**2*coeff(i, i, d),
                     comb(34, 17)*comb(256, i)*comb(256-i, i)) for i in range(18))

    return (255*Q(comb(256, 34), comb(254, 34)) *
            sum(d//2*single(d) for d in [2**i for i in range(1, 9)]))


def tail():
    # For each exact support size m, bound the fraction of 34-sets assigned.
    first = second = 0
    for m in range(59, 92):
        prices = [Q(johnson(254-j, m-j, 33-j)*comb(254, j)*comb(m, 34),
                    comb(m, j)*comb(254, 34))
                  for j in range(34) if (m-j)**2 > (254-j)*(33-j)]
        fraction = min(prices)
        b = Q((comb(m-33, 2)-comb(25, 2))*34, m-33)
        first += fraction*b
        second += fraction*b*b
    # The sampled 17-sets are feasible as at least 26 points are omitted.
    main = Q(comb(254, 34), 256*B)*(first + upper_root(second*grid_moment()))
    require(johnson(254, 92, 33) == 182)
    rest = Q(181*comb(143, 32)*comb(110, 2), 33*B)
    large = Q(U33*2**22*comb(221, 2), B)
    require(main+rest+large < 64)
    print("Mean excess above the 25-site cap < 64")


def level_price():
    price = Q(K*comb(254, 2)*comb(254, 34), B)
    a = Q(2*(comb(34, 17)-comb(34, 10)), 34*15)
    b = max(Q(l-1, 2) - Q(comb(34, min(l, 17)), 34)/a for l in range(1, 26))
    r = 221*b
    s = 110+comb(25, 2)
    require(s < r < 1501 and price < a*(1501-r)*(1501-s))
    n, freq, pairs = shadow_tables()
    c2, beta = Q(37, 5)**2, Q(1, 2)
    mean, var, h1 = shadow_price(c2, beta, n, freq, pairs)
    loss = upper_root(var*(Q(n, 33*B)-1))
    anti = 4 + Q(comb(127, 4)*comb(246, 24), 5*25*B)
    price = mean-loss-anti*h1-c2*Q(41504, 1000)
    require(mean > Q(453996, 100) and var < Q(171847, 100))
    require(loss < Q(134033, 1000) and anti < Q(4655, 1000))
    require(price > Q(20865, 10))
    print("Mean equal-level pairs < 1565, mean ordinary exchanges > 1043")


if __name__ == "__main__":
    source = Path(__file__).with_name("probe_list_triple_ratios.cpp")
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"energies")
        run(["c++", "-std=c++17", "-O3", str(source), "-o", exe], check=True)
        run([exe], check=True)
    kernel()
    tail()
    level_price()
