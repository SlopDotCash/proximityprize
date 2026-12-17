#!/usr/bin/env python3
"""Exact Fourier moments and intersection bounds for fixed-product selectors."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb

B = 154095187621958656428822154526901524485
U33 = 2748060743418748785683452687
PAIRS = 252 * (comb(127, 2) + comb(128, 2))
BASE = Q(256 * 30, 29)
ORDERS = [2**i for i in range(1, 9)]


def require(cond):
    if not cond:
        raise ArithmeticError("product sample certificate failed")


@lru_cache(None)
def coeff(a, b, order):
    """Coefficient of U^a V^b in the character product on the full grid."""
    if a == b == 0:
        return 1
    total = sum(256 * (-1)**(i+j+1) * comb(i+j, i) * coeff(a-i, b-j, order)
                for i in range(a+1) for j in range(b+1)
                if i+j and (i-j) % order == 0)
    require(total % (a+b) == 0)
    return total // (a+b)


def moment(k, order):
    return sum(Q(comb(k, i) * comb(29-k, i) * coeff(i, i, order),
                 comb(29, k) * comb(256, i) * comb(256-i, i)) for i in range(k+1))


def envelope(n, k):
    moments = [moment(k, d) for d in ORDERS]
    require(all(0 <= m <= 1 for m in moments))
    return (255 * Q(comb(256, 29), comb(n-4, 29)) *
            sum((d//2)*m for d, m in zip(ORDERS, moments)))


def johnson(n, s, u):
    den = s*s-n*u
    require(den > 0)
    return n*(s-u)//den


def charge(n, l, j, m):
    # Weighted conditional intersection bound for all sets of size
    # m in an interval starting at l. Normalize by 29-sample mass.
    v, u = n-4-j, 29-j
    a, t = l-4-j, m-4-j
    require(0 <= u < a <= t and a*a > v*u)
    factor = Q(2*a*t-a*a-v*u, v*(t-u))
    return factor * Q(comb(m-4, j)*comb(n-4, 29), comb(n-4, j)*comb(m-4, 29))


def g(m):
    r = max(15, 64-m)
    d = max(r, 31-r)
    return Q(comb(m-33, 2)*(d+1), d)


def sample(n, main_limit, error_limit, small_limit, edge_limit):
    require(28 * 8 <= 256)
    small = Q(0)
    for m in range(42, 49):
        u = g(m)
        require(u < BASE)
        small += u*u*envelope(n, m-35)/(4*(BASE-u))
    require(0 <= small < small_limit)
    first, second = BASE, BASE**2
    require(all(g(m) <= BASE for m in range(49, 56)))
    l = 56
    for h, j in [(56, 27), (59, 26), (64, 25), (70, 23), (79, 20), (91, 13)]:
        interval = range(l, h+1)
        require(all(g(m) >= BASE for m in interval))
        first += max((g(m)-BASE)/charge(n, l, j, m) for m in interval)
        second += max((g(m)**2-BASE**2)/charge(n, l, j, m) for m in interval)
        l = h+1
    require(first < main_limit and second*envelope(n, 14) < error_limit**2)
    scale = Q(PAIRS*comb(n-4, 29), 256*465*B)
    edges = scale*(main_limit + error_limit + small_limit)
    require(edges < edge_limit)
    print(n, "sites, main <=", main_limit, "Fourier <=", error_limit,
          "small <=", small_limit, "exchange count / B <", edge_limit)


def conclusion(n, edge_limit, fraction, labels):
    # Discard the messages supported on a reference of size at least 92.
    require((528*fraction)**2 * B > comb(n, 31) * (528*fraction+edge_limit))
    require(2*528*fraction*B > comb(n, 31))
    # Bound the discarded part if all references are smaller than labels.
    # There can be at most one large reference above the union cutoff.
    cutoff = (n+33)//2
    large = johnson(n, 92, 33)
    require(2*(cutoff+1) > n+33)
    rest = Q((large-1)*comb(cutoff, 32), 33)
    # Pad the largest support to labels-1 and bound the nontrivial
    # Fourier coefficients by division by the missing factors.
    k = labels-1
    extra = sum((d//2)*sum(comb(256//d, i)*comb(256-k+32-i*d, 33-i*d)
                           for i in range(33//d+1)) for d in ORDERS)
    missing = rest + Q(comb(k, 33) + extra, 256)
    require(missing < (1-fraction)*B)
    # A single larger reference suffices also for the palette estimate.
    palette = rest + (2**22) * U33
    require(palette < Q(B, 10000))
    print(n, "sites, residual fraction <", fraction, "large references <=",
          large, "forced support >=", labels, "palette contribution < B/10000")


if __name__ == "__main__":
    sample(254, Q(276), Q(75, 10), Q(23, 100), 4560)
    sample(255, Q(2763, 10), Q(71, 10), Q(20, 100), 5155)
    conclusion(254, 4560, Q(87, 100), 227)
    conclusion(255, 5155, Q(987, 1000), 213)
