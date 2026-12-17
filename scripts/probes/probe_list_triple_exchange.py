"""Exact arithmetic for three-site exchanges and 34-site reconstruction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from probe_list_exchange_cycles import B, require, shadow_tables
from probe_list_reciprocal_matching import P
from probe_list_product_samples import U33

OUT = comb(221, 3)
PAIRS = comb(221, 2)
MU = F(B * OUT, comb(254, 36))
BIAS = F(comb(256, 32), 33 * B)
PENCIL = F(2259114 * comb(245, 27), comb(254, 36))


def shape(values):
    """Orbit key under simultaneous rotation of all exponents."""
    h = sorted(values)
    return min((tuple((j-i) % 256 for j in h[k:]+h[:k])
                for k, i in enumerate(h)), default=())


def stabilizer(s):
    return sum(tuple(sorted((i-j) % 256 for i in s)) == s for j in s) if s else 256


def exceptional():
    """Two possible nonantipodal losses for one nonantipodal gain."""
    g = pow(7, (P-1)//256, P)
    grid = [pow(g, i, P) for i in range(256)]
    require(len(set(grid)) == 256 and pow(g, 256, P) == 1)
    cs = [Counter() for _ in range(5)]
    for v in range(1, 128):
        ratio = {i: (1-a)*pow(grid[v]-a, -1, P) % P
                 for i, a in enumerate(grid) if i not in (0, v)}
        buckets = {}
        for i, j in combinations(ratio, 2):
            buckets.setdefault(ratio[i]*ratio[j] % P, []).append((i, j))
        for key, bucket in buckets.items():
            if len(bucket) > 2:
                require(key*grid[v] % P == 1)
                require(all((i+j) % 256 == v for i, j in bucket))
            if len(bucket) != 2:
                continue
            (i, j), (k, l) = bucket
            if j-i == 128 or l-k == 128:
                continue
            require(len({i, j, k, l}) == 4)
            for r in range(5):
                cs[r].update(shape(a) for a in combinations((i, j, k, l), r))
    # Each orbit of j-subsets has 256/s members and degree s times
    # the unrotated count, where s is its stabilizer size.
    sums = [sum(v*v*256*stabilizer(s) for s, v in c.items()) for c in cs]
    for i in range(4, -1, -1):
        sums[i] -= sum(comb(j, i)*sums[j] for j in range(i+1, 5))
    n = 256*sum(cs[0].values())
    require(n == 7999488 and sum(sums) == n*n)
    require(sums == [60064439228416, 3855638028288, 71351218176, 371597312, 8189952])
    p = lambda i: F(comb(32, i), comb(256, i))
    mu = n*p(4)
    var = sum(sums[i]*p(8-i) for i in range(5))-mu*mu
    diff = F(214237, 100)*F(29, 33)-mu
    require(diff > 0 and diff**2 > (BIAS-1)*var)
    print("Nonproduct double buckets per selector below 2142.37")


def prices():
    n, freq, pairs = shadow_tables()

    def moments(price):
        g = [F(0)]
        for t in range(1, 17):
            g.append((33*price(t)-2*t*g[-1])/(33-2*t))
        mu = sum(g[i]*x for i, x in enumerate(freq))/n
        var = sum(g[i]*g[j]*x for (i, j), x in pairs.items())/n-mu*mu
        return mu, var

    a, b = moments(lambda t: max(F(0), F(1, 3)-F(2, t+1)))
    require(a < F(913, 10000) and 0 <= b < F(819, 10000)**2)
    for level, cap in [(1529, 1059), (1037, 731)]:
        diff = (cap-F(2*level, 3))/110-a
        require(diff > 0 and diff**2 > (BIAS-1)*b)
    u, v = moments(lambda t: F(max(0, t-4)))
    require(u < F(10839, 1000) and 0 <= v < F(3863, 1000)**2)
    print("Product charge below 1059 at every prime and 731 at BLS")


def disjoint():
    c = comb(33, 3)
    require(c == 5456 and OUT == 1774630)
    require(comb(254, 30) == 885089419071643852529309384035601062575)
    minimum = F(c, OUT)*(F(435*B*c, 444*comb(254, 30))-F(73038, 444))
    require(minimum > F(23554, 10000))
    # Cost of flat windows with truncated levels.
    mean = F(23*1501, 219*PAIRS)
    high = F(8*comb(25, 3)+comb(21, 3), OUT)
    diff = 3*F(346, 1000) - mean*(132+F(10839, 1000))
    require(diff > 0 and diff**2 > BIAS*high*mean*F(3863, 1000)**2)
    # Large supports and the increment from truncation.
    tail = (181*F(comb(143, 32)*comb(110, 2), 33)+2**22*U33*PAIRS)/B
    require(tail < 2)
    require(all(comb(l, 3)-comb(25, 3) <= 28*(comb(l, 2)-comb(25, 2))
                for l in range(26, 59)))
    require(F(176*(28*28+45*2), OUT) < F(87, 1000))
    extra = 41*F(3, 221)*(F(comb(254, 32), B)-33)/528
    require(extra < F(271, 1000))
    require(3*PENCIL/MU < F(17, 1000))
    ratio = 146*(F(23554, 10000)-1-F(346+87+271+17, 1000))
    require(ratio > 92)
    print("Mean disjoint exchanges above 2.3554 and ratio witnesses above 92")


def graphs():
    require(MU > F(36696, 10000) and PENCIL < F(2025, 100000))
    flat = F(1501*23+28*219, PAIRS*219)
    require(flat < F(764, 100000))
    require(F(comb(25, 2), comb(36, 2))*22 >= 10)
    require(F(comb(27, 2), comb(36, 2))*22 >= 10)
    for cost, edges, regular, degree in [(1059, 841, 749, 4), (731, 1004, 894, 5)]:
        spend = F(3, PAIRS)*(110+cost+F(214237, 300))+flat
        surplus = MU*(1-spend)-2-PENCIL
        all_edges = comb(220, 2)*surplus/22
        good = all_edges*F(comb(34, 2), comb(36, 2))
        require(all_edges > edges and good > regular)
        peel = (degree-1)*220-comb(degree, 2)
        require(regular > peel)
        print("Mean edges above", edges, "regular above", regular,
              "surviving minimum degree", degree, "above", regular-peel)


def quartic():
    # A doubly charged common-product pair costs (l-1)/(2l)
    # per orientation once missed selectors have paid for it.
    second = F(2610*1501+(24310+2610)*28, 2*comb(221, 4))
    require(2610 == 8*comb(25, 2)+comb(21, 2))
    require(second < F(2415, 100000))
    for degree in range(3, 18):
        for t in range(degree-1, 17):
            surcharge = max(F(0), F(1, 3)-F(2, 1+t))
            require(F(degree-1, 2*degree) <= F(5, 12)+surcharge/4)
    for level, cost, goal in [(1529, 648, 156), (1037, 443, 494)]:
        margin = (cost-F(5*level, 12))*4/110-F(913, 10000)
        require(margin > 0 and margin**2 > (BIAS-1)*F(819, 10000)**2)
        # Work with the printed rounded values, in the adverse directions.
        slope = (3*(1-F(goal, 10000))-F(2415, 100000))*F(37, 4)
        slope -= 37*F(3, PAIRS)*(110+cost+F(214237, 300))
        require(slope > 0)
        require(slope*F(36696, 10000) > 74+37*F(2025, 100000))
        print("Population fraction in windows with four rich deletions above",
              F(goal, 10000))


if __name__ == "__main__":
    disjoint()
    graphs()
    quartic()
    exceptional()
    prices()
