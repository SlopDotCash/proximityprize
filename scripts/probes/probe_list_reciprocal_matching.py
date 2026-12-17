#!/usr/bin/env python3
"""Exact BLS pair classification and reciprocal matching bounds, d = 3,...,7."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, prod

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // (1 << 128)
X = comb(254, 2)
U = F(78606, 10**6)
SLOPE = F(31, 1000)
OFFSET = F(17, 100000)


def require(condition):
    if not condition:
        raise ArithmeticError("reciprocal matching check failed")


def classify():
    """Rotation and reversal put the gained pair at exponents 0, v."""
    g = pow(7, (P-1)//256, P)
    grid = [pow(g, i, P) for i in range(256)]
    require(len(set(grid)) == 256 and pow(g, 256, P) == 1)
    doubles = []
    for v in range(1, 129):
        ratio = {i: (1-a)*pow(grid[v]-a, -1, P) % P
                 for i, a in enumerate(grid) if i not in (0, v)}
        buckets = {}
        for i, j in combinations(ratio, 2):
            buckets.setdefault(ratio[i]*ratio[j] % P, []).append((i, j))
        require(sum(map(len, buckets.values())) == comb(254, 2))
        doubles.append(sum(len(bucket) == 2 for bucket in buckets.values()))
        for key, bucket in buckets.items():
            if len(bucket) < 3:
                continue
            require((v == 128 and key == 1 and all(j-i == 128 for i, j in bucket))
                    or (key*grid[v] % P == 1
                        and all((i+j) % 256 == v for i, j in bucket)))
    print("Double buckets, maxima off and on antipodes:", max(doubles[:-1]), doubles[-1])
    require(max(doubles[:-1]) == 374 and doubles[-1] == 15876)
    require(374*X + 127*15876 < 450*X)


def exp_bounds(x):
    """Outward rational bounds. Subsequent term ratios are below 1/2."""
    require(0 <= x < 50)
    total = term = F(1)
    for i in range(1, 101):
        term *= x/i
        total += term
    return total, total+term


def prefactor(d):
    k, r = 34-d, d-2
    m = k//2
    return (F(comb(254, k), B*comb(33, k))
            * F(X**(m+r), prod(comb(254-2*i, 2) for i in range(m)))
            * SLOPE**m * exp_bounds(13*m*U)[1])


def low_degree(d):
    # Breakpoints for the number of incidences outside a proper span.
    r = d-2
    loss = 127*(d-3)
    floor = F(5680-16*loss, X)
    offset = F(126*loss, X)
    limit = 2 + F(124*127*d, X)
    require(floor > 0 and floor+offset <= limit)
    return max((a+OFFSET)**15 / max(floor, a-offset)**r
               for a in [floor, floor+offset, limit])


def high_degree(d):
    # Ordinary row of multiplicity one weighs 1, double row weighs 12.
    # In a fixed regime the numerator/denominator ratio is bounded by
    # its maximum over H. No factor for the number of (e,w) bins.
    r = d-2
    loss = 127*(d-3)
    W = 1 + F(12*450, X)
    V = 1 + F(127, X)

    def ratio(e, w, j):
        a = min(w, 1+(w-1)/11) + F(126*e, X)
        result = (a+OFFSET)**14 * V**j
        if j >= 2:
            result /= e*(e-1)
        if j > 2:
            result /= (e-loss)**(j-2)
        if j < r:
            c = max(F(5680-10*e-2*loss, X), w-F(12*loss, X))
            require(c > 0)
            result *= (W/c)**(r-j)
        return result

    def knots(e):
        yield from (F(0), F(1), F(12))
        t = F(5680-10*e+10*loss, X)
        if 0 <= t <= 12:
            yield t

    cases = [(0, 1, 0), (2, 410, 2), (411, 127*d, r)]
    return sum(max(ratio(e, w, j) for e in range(lo, hi+1) for w in knots(e))
               for lo, hi, j in cases)


def degree_seven():
    # Twelve pairs and one triangle with half weight on each edge.
    slope = F(308, 10000)
    m = F(27, 2)
    for i in range(33):
        require(slope*(i+OFFSET)*exp_bounds(F(13, i+1))[0] >= 1)
    require(33*slope > 1 and 1+13*m*(U-F(85, 1000)) < 0)
    triples = 128*10*9*8 + 400*11*10*9
    require(128*10+400*11 == 5680 and triples > 15*X)
    prefactor_sq = (
        F(comb(254, 27), B*comb(33, 27))
        * X**5 * exp_bounds(13*m*U)[1]
        * prod(F(X, comb(254-2*i, 2))*F(127-i, 127) for i in range(12))
        / (230*229*228))**2 * (2*X)**3 * slope**27
    K = F(3373, 1000)
    require(prefactor_sq < K**2)
    V = F(1004, 1000)
    W = 1+10*V/X
    require(V > 1+F(127, X))
    loss = [0, 1, 3, 128, 508]
    total = F(0)
    # For j=0 encode a repeated triple first. Otherwise use j exceptional rows.
    for low, high, ymax, j, cap in [
            (0, 6, F(1, 20), 0, 567), (7, 25, F(1, 20), 3, 54),
            (26, 150, F(1, 5), 3, 6), (151, 889, F(1), 4, 32)]:
        for e in range(low, high+1):
            factor = V**j/prod(e-i for i in loss[:j]) if j else F(1, 15)
            for z in [F(0), F(1616, X), 1+ymax]:
                c = max(F(600, X), z-F(1016, X))
                cost = K * factor * (W/c)**(5-(j or 3))
                require(cost**2*(z+F(126*e, X)+OFFSET)**27 < F(cap, 1000)**2)
        total += F(cap, 1000)
    for ymin, high, cap in [(F(1, 20), 25, 60), (F(1, 5), 150, 17)]:
        for y in [ymin, F(1)]:
            cost = K * 450**5/prod(y*X-i for i in loss)
            require(cost**2*(1+y+F(126*high, X)+OFFSET)**27 < F(cap, 1000)**2)
        total += F(cap, 1000)
    bound = F(257*comb(127, 11)*comb(232, 11), B)+(total+13*m*U)/(1+13*m*U)
    require(total == F(736, 1000) and bound < F(99, 100))
    print(f"d=7 product credit/B < {total}   M/B < {(int(10**6*bound)+1)}/1000000")


def check():
    require(prefactor(7) > 18)
    require(comb(254, 31) < U*528*B)
    require(3*comb(254, 31) < 496*B)
    for i in range(33):
        lower = exp_bounds(F(13, i+1))[0]
        require(SLOPE*(i+OFFSET)*lower >= 1)
    require(33*SLOPE > 1)
    exceptional = F(257*comb(127, 11)*comb(232, 11), B)
    require(exceptional < F(8, 1000))
    require(F(528*1000, 85)-528 > 5680)
    for d in range(3, 7):
        m = (34-d)//2
        require(1+13*m*(U-F(85, 1000)) <= 0)
        bound = prefactor(d)*(low_degree(d) if d <= 4 else high_degree(d))
        total = (bound + 13*m*U)/(1 + 13*m*U)
        if d >= 5:
            total += exceptional
        print(f"d={d} product credit/B < {(int(10**6*bound)+1)}/1000000"
              f"   M/B < {(int(10**6*total)+1)}/1000000")
        require(total < F(96, 100))


if __name__ == "__main__":
    classify()
    check()
    degree_seven()
