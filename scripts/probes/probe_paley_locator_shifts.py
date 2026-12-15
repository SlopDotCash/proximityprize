#!/usr/bin/env python3
"""Rational certificates for locator shift averages and all-point growth."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, prod

from probe_paley_shift_multiplicities import require


H = 2**30
TAU = 62914559
ETA = F(6, 10**7)


def exp_lower(x):
    """Bound exp(x) from below by raising a truncated series for exp(x/128)."""
    require(x >= 0, "Taylor expansion needs a nonnegative argument")
    return sum((x/128)**i/factorial(i) for i in range(13))**128


def all_points():
    t = H//16
    for n in (H, H-1):
        for size in (t, H-t):
            require(F(size*(n-size), n) >= TAU, "binomial exponent")
    a = F(988, 1000)
    b = F(48, 100)
    require((1-F(2*4096, 700000))*(H-1) > a*H, "retained sites")
    require(a*a/2 > b, "pair products")
    m = H**3/F("28.5")
    ell = b*H**2
    require(m/ell**2 < F(99, 100000)**3, "point term")
    require(1/ell < F(1, 100000)**3, "line term")
    require(F("3.001")**3 < F("28.1")*a**3, "growth recurrence")
    require(b*F("28.1")/H > (F("28.1")/F("28.5"))**2048, "eleven steps")
    peak = F("28.5")/(1-F(169, 8192))**2
    require(peak < F("29.714"), "Parseval")
    tail = (H+1)/exp_lower(F(TAU, 700000))
    require(tail*H**3 < F("0.002"), "Fourier error")
    require(H*tail < F("0.001"), "product error")
    require(F("29.716") < 30*F("0.999"), "conditional atom")
    require((H**2+29)//30 == 38430716820228233, "support")
    print("universal support bound", (H**2+29)//30)


def almost_all():
    ratio = F(H**2, H**2-1-H)
    small = sum(gcd(d, H) for d in range(2, 601))
    require(small == 3139, "small-order count")
    require(1-600**2*ETA == F("0.784"), "small-order mean")
    require(small*ratio/(H*F("0.784")**2) < F("0.000005"), "small orders")
    for bits, r, cap, moment, exc in [(160, 7, 475, F("4.005"), F("0.01")),
                                     (256, 11, 425, F("8.00001"), F("0.02"))]:
        bound = F(2**bits*factorial(r), H**(r-1)) + (r-2)*ratio - 1
        require(bound < moment, "average moment")
        lower = 2*sum((1-ETA*j*j)**(2*r) for j in range(1, 301))
        require(lower > cap, "large order")
        require(moment/cap + F("0.000005") < exc, "exceptional fraction")
        print("bit bound", bits, "moment below", moment, "power sum above", cap)
    change = F(2, H-1)
    near = 475*(H+1)/F("0.99")**22/exp_lower(TAU*(ETA-change))
    require(near < F("0.000029"), "near characters")
    require(TAU*(F("0.01")-change) > 400, "far characters")
    require(2**286*(H+1)*10**6 < 2**400, "far tail")
    require(F(100003, 99997) < F("1.0001") and F(99997, 100003) > F("0.9999"),
            "conditioning")


def collision_identity(p, h, r):
    """Check root savings for every equal-product tuple pair, including repeats."""
    grid = {x for x in range(1, p) if pow(x, h, p) == 1}
    shifts = set(range(1, p))-grid
    require(len(grid) == h, "grid size")
    buckets = {c: [] for c in grid}
    for x in product(grid, repeat=r):
        buckets[prod(x) % p].append((sorted(x), [prod(z-y for y in x) % p for z in shifts]))
    total = diag = hits = 0
    for pairs in buckets.values():
        for (x, u), (y, v) in product(pairs, repeat=2):
            cnt = sum(a == b for a, b in zip(u, v))
            total += 1
            hits += cnt
            if x == y:
                diag += 1
                require(cnt == len(shifts), "identical locators")
            else:
                require(cnt <= r-2, "root saving")
    require(total == h**(2*r-1) and diag <= factorial(r)*h**r, "tuple counts")
    require(hits <= (r-2)*total + len(shifts)*diag, "total collisions")
    print("p", p, "order", h, "r", r, "ordered pairs", total, "hits", hits)


if __name__ == "__main__":
    all_points()
    almost_all()
    for case in [(13, 4, 3), (17, 4, 4), (19, 6, 3), (41, 8, 3)]:
        collision_identity(*case)
