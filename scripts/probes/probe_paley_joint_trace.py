#!/usr/bin/env python3
"""Rational certificates for the joint signed-response trace bound."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import product
from math import isqrt

from probe_paley_shift_multiplicities import require


# lambda and the slope cutoff a in millionths, trace cap in billionths.
CASES = (
    (500000, 656700, 614092431),
    (509500, 662242, 625708439),
    (525000, 671443, 644635147),
    (550000, 686665, 674966565),
    (600000, 718240, 734125299),
    (650000, 750975, 790015660),
    (700000, 784600, 841332507),
    (750000, 819000, 886962299),
    (800000, 854060, 925943294),
    (850000, 889735, 957436243),
    (900000, 925970, 980702220),
    (950000, 962740, 995085484),
    (990000, 992488, 999800671),
)


def log_bounds(x, n=48):
    """Enclose log(x) by the atanh series and a geometric tail."""
    t = (x-1)/(x+1)
    require(0 < t < 1, "log argument")
    lo = 2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    return lo, lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))


def certify(raw_lam, raw_a, raw_cap):
    lam, a, cap = F(raw_lam, 10**6), F(raw_a, 10**6), F(raw_cap, 10**9)
    require(F(1, 2) <= lam < a < (1+lam)/2, "slope increasing")
    require(lam < cap < 2*lam-lam**2, "energy range")
    k = 2*(a-lam)*(1-a)/lam
    h = F(1, 2)+k/4
    j = lam+h-1
    require(h < a, "positive tangent denominator")
    L0 = (cap+lam**2)/(2*lam)
    J = 4*(L0+lam-1)**2/((4*L0-2)*2*lam)
    require(a < L0 < 1 and k < J, "opposite orientation pays for energy deficit")

    maximum = (1-cap)/2
    eta = (a-lam)/maximum
    lower = 4*(1-lam)*eta - 4*eta**2*maximum - 2*(1-lam)*eta**3*maximum/(3*lam**2)
    q = F(isqrt(int((2*cap-1)*10**12)), 10**6)
    require(0 < q and q*q <= 2*cap-1, "median")
    require(lower > 2/(1+q)**2, "prefix deficit absorbs positive chord term")

    basic = (1-2*lam+2*lam**2 + 4*lam*(a-lam) - 2*lam**2*(1/a-1/lam)
             + ((1+a)/2-h+2*j)*(1-a) - k*lam**2*(1/a-1))
    left = log_bounds(a/lam)
    right = log_bounds((1-h)/(a-h))
    lo = basic-4*lam*left[1]+j*j*right[0]
    hi = basic-4*lam*left[0]+j*j*right[1]
    require(cap-F(1, 10**9) < lo <= hi < cap, ("trace enclosure", raw_lam))
    print(f"area >= {1/(2*lam)}, a={raw_a}/10^6, trace <= 0.{raw_cap:09d}")


def chord_check():
    """Check the rearrangement before applying any Paley inequality."""
    count = 0
    for m, n in [(2, 3), (3, 3), (3, 2)]:
        for entries in product((-1, 1), repeat=m*n):
            rows = []
            for i in range(m):
                row = entries[i*n:(i+1)*n]
                sign = 1 if sum(row) >= 0 else -1
                rows.append((F(abs(sum(row)), n), {j for j in range(n) if row[j] != sign}))
            rows.sort(key=lambda r: -r[0])
            lhs = 0
            for _, a in rows:
                for _, b in rows:
                    common = len(a & b)
                    g = n-2*len(a ^ b)
                    lhs += g*g+16*common*(min(len(a), len(b))-common)
            prefix = 0
            for i, (q, _) in enumerate(rows, 1):
                next_q = rows[i][0] if i < m else 0
                prefix += (q-next_q)*sum(
                    (i-2*sum(j in a for _, a in rows[:i]))**2 for j in range(n)
                )
            rest = 1+sum(
                2*(1-F(2*i+1, m))*(q*q-q)-2*q
                for i, (q, _) in enumerate(rows)
            )/m
            require(F(lhs, m*m*n*n) == 2*prefix/(n*m*m)+rest, "chord identity")
            count += 1
    print(f"Exact chord and prefix identities on {count} sign tables")


if __name__ == "__main__":
    chord_check()
    for case in CASES:
        certify(*case)
