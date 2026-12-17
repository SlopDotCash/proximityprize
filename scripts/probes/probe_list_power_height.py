#!/usr/bin/env python3
"""Exact arithmetic and finite tests for the two scalar height arguments."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random


def check(test):
    if not test:
        raise ArithmeticError("failed contact comparison")


def constants():
    k, m = 2**27, 2**126
    n, t, d = 8*k, 17*k//16, k-1
    r = Q(1, 110)
    loss = n*(1+r)**2/m
    saving = 2*r*(t-d)-r*r*(n+d-2*t)-loss
    check(loss <= Q(1, 12100) and saving >= Q(k, 1760)+Q(1, 55))
    for j in [1, 1760, m//2048]:
        h = j*(Q(k, 1760)+Q(1, 55)-(1+r)*j*k/m)
        check(h > (0 if j == 1 else k))
    c = Q(114, 113)
    check(c*c <= 4*29*(c-1))
    check(c*t-(c-1)*n == k+Q(k, 904))
    check(Q(1760, m)*(n+1760*d/(1-Q(1760, m))) < Q(k, 904))
    check(Q(4*32**2*d+32*n, m) < 1)
    for j in [33, 2**59]:
        check(Q(2, j)+Q(4*j*j+8*j, m) < Q(1, 16)-Q(2, 1060))
    for q in range(2, 112):
        j = 1+(m-1)//(q-1)  # sublist size m+1
        check(j >= Q(m+1, 110) and 1+(q-1)*(j-1) < m+1)
        check(j*(j+1)//2-1+m*(m+1)//2 < 2**254)
    check(Q(1, 1760)-8*(1+r)**2/2**26-Q(111, 110*2048) > Q(1, 14000))
    check(28000*2048 < 2**26 and 2**26*(t-d) > n)
    # Rational specialization at m+1 rows, 31-degree denominator.
    check(sum(range(33))+31 == 559)
    check(111-3+31 == 139 and 2**139 < 2**254)
    check(m+1-31*111-31 > (2*111-1)*32)
    check(m*(m+1)//2+(m+1)*n+140*559*2**139 < 2**254)
    check(n-d < 112*(t-d))
    for order, degree in [(1, 53193770617979), (2, 454868), (3, 42)]:
        for u in [degree, degree+1]:
            check(u**(2**order) < 2**254)
            bound = sum((224*k)**(order-h)*u**(2**h*(order-h+1))
                        for h in range(order+1))
            check((bound < m) == (u == degree))
        print("Last certified jet degree at order", order, "is", degree)
    rows = [(2, 549453858, 21, 42, 60, 274, 67),
            (4, 278921216, 25, 76, 98, 376, 93),
            (8, 142606336, 31, 111, 139, 559, 120),
            (16, 71303168, 63, 239, 299, 2143, 238)]
    for rate, t0, j, q, dim, b, bits in rows:
        k0 = n//rate
        check(q == 1+(n-t0)//(t0-k0+1))
        check(j == (n-1)//(4*(t0-k0)))
        for s in [j+1, 2**59]:
            check(Q(n, 4*s)+Q(4*s*s*(k0-1)+s*n, m) < t0-k0+1)
        check(dim == q-3+j and b == comb(j+2, 2)+j)
        check((b*(dim+1)*comb(dim, j)).bit_length() == bits)
        check(m-j*q-j > (2*q-1)*(j+1))
        check((j+1)+(q-1)*(j+2) < 2**254)
        check(max(j*j, 2*j) < 2**59)
        print("Rate 1/"+str(rate), "excluded from", j+1, "specialization bits", bits)
    check(2**158+2**238 < 2**254*(Q(1, 2)-Q(1, 2**129)))
    print("Eighth-rate inequalities and 110 generic dimension cases passed")


def valuation(x, p, cap):
    for i in range(cap):
        if x % p:
            return i
        x //= p
    return cap


def local_demands():
    # For every monic polynomial of these degrees over Z/27Z,
    # take all its solutions to each positive demand.
    p, cap, count = 3, 3, 0
    residues = range(p**cap)
    for j in (1, 2, 3):
        for coeff in product(residues, repeat=j):
            vals = []
            for x in residues:
                y = 1
                for a in coeff:
                    y = y*x+a
                vals.append(valuation(y, p, cap))
            for h in range(1, cap+1):
                roots = [x for x in residues if vals[x] >= h]
                if not roots:
                    continue
                weights = [1+x % 5 for x in roots]
                contacts = sum(
                    weights[i]*weights[l]*valuation(roots[i]-roots[l], p, h)
                    for i, l in product(range(len(roots)), repeat=2))
                check(j*contacts >= h*sum(weights)**2)
                count += 1
    print("Weighted local demands passed", count)


def stem(intercepts):
    # H is the lower envelope of lines with slopes 0 through j.
    cuts = {Q(0), Q(1)}
    for i, l in combinations(range(len(intercepts)), 2):
        x = Q(intercepts[i]-intercepts[l], l-i)
        if 0 < x < 1:
            cuts.add(x)
    cuts = sorted(cuts)
    mean = second = 0
    slopes = set()
    for a, b in zip(cuts, cuts[1:]):
        x = (a+b)/2
        s = min(range(len(intercepts)), key=lambda i: intercepts[i]+i*x)
        mean += (b-a)*s
        second += (b-a)*s*s
        slopes.add(s)
    end = min(z+i for i, z in enumerate(intercepts))
    check(mean == end-min(intercepts))
    return mean, second, s, end, len(slopes)


def rational_boundary():
    # Random valuations of the coefficients of A and B in the word
    # chart. The word is zero on the output side after translation.
    rng = Random(142606336)
    cases, fractional = [0, 0], [0, 0]
    for _ in range(2800):
        j = rng.randint(2, 11)
        pairs = [(rng.randint(-6, 8), rng.randint(-6, 8)) for _ in range(j+1)]
        mean, second, s, end, slopes = stem([min(a, b) for a, b in pairs])
        _, _, l, end1, _ = stem([min(a, b+1) for a, b in pairs])
        u = end1-end
        check(u in (0, 1))
        cases[u] += 1
        fractional[u] += int(slopes > 1)
        if u:
            check(second-mean**2 >= mean-s)
        else:
            check(mean >= l)
        for y in (Q(0), Q(j), mean, s+Q(1, 2), l-Q(1, 2), Q(rng.randint(0, 9*j), 9)):
            square = y*y-2*y*mean+second
            correction = s if u else 2*y-l
            check(square+correction >= y-Q(1, 4))
    check(min(fractional) > 0)
    print("Boundary values 0 and 1", cases, "with jumps inside the stem", fractional)


if __name__ == "__main__":
    constants()
    local_demands()
    rational_boundary()
