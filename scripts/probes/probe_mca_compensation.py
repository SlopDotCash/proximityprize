#!/usr/bin/env python3
"""Check the compensation thresholds and exercise a genuine loss and replacement."""

from fractions import Fraction
from math import comb

from probe_mca_private_subsets import B, P, evaluate, interpolate, vanisher
from probe_mu64_unit_lattice import require

N = 2**30
M = 2**22
A = 132*M+2452
LABELS = B+1
FIELD = 52435875175126190479447740508185965837690552500527637822603658699938581184513
# Spare degrees, upper limit on singleton sites, largest small defect, cutoff.
ROWS = [
    (133, M//4, 6, 300),
    (136, 4*M+4096, 6, 300),
    (140, 8*M, 6, 300),
    (150, 18*M, 6, 300),
    (200, 45*M, 7, 300),
    (256, 65*M, 7, 300),
    (600, 102*M, 7, 300),
    (2048, 118*M, 8, 160),
    (10000, 122*M+M//2, 9, 0),
    (30000, 123*M+M//2, 10, 0),
]


def check():
    require(LABELS+2*LABELS**2 < FIELD and LABELS*(N+1) < FIELD, "field room")
    for s, i, c, cutoff in ROWS:
        ground = N-i-1
        require(A < ground and c < s < ground and 2*(s+1) < 4*M, "point counts")
        alpha = Fraction(A, ground)
        rho = Fraction(s, ground)
        a = LABELS*alpha**s
        b = LABELS*s*alpha**(s-1)
        e = LABELS*rho**c
        slope = rho+Fraction(ground+1, 2)*rho**2
        f = comb(s, c-1)*alpha**(s-c+1)
        require(a+e+slope*cutoff < 1, "without a replacement")
        require(b+e+(slope+f)*(cutoff+1) < cutoff+1, "with a replacement")
        print("spare", s, "forced singleton sites >", i)
    for g in (2451, 2452):
        gap = 4*M+g
        b = 124*M-g
        require(2*b//(gap+1) == 61, "long indices")
        require(2*b+2-61*gap < gap+136, "full syndrome rank versus 61 indices")
        require(gap+136 < 4*M+4096, "syndrome height")


def genuine(xs, u, v, k, t):
    folded = [(u[x]+t*v[x]) % P for x in xs]
    return (not any(interpolate(xs, folded)[k:])
            and any(interpolate(xs, [v[x] for x in xs])[k:]))


def controls():
    # Multiplication by a root at an essential site can destroy the event.
    u, v = {}, {}
    for x in range(1, 13):
        u[x], v[x] = 0, int(x == 1)
    before = [1, 2, 3, 4]
    require(genuine(before, u, v, 1, 0), "singleton discrepancy")
    require(not genuine(before+[5], u, {x: 0 for x in v}, 3, 0), "erasure")

    # Two affine families whose discrepancies run through the same site.
    # At 9 and 10 each hits its folded value on its own challenge.
    for x in range(1, 5):
        u[x], v[x] = 3, 2
    for x in range(5, 9):
        u[x], v[x] = 7, 5
    for x in (9, 10):
        u[x], v[x] = 0, 0
    heads = [(3, 2, [1, 2, 3, 4]), (7, 5, [5, 6, 7, 8])]
    old = {(-a*pow(b, -1, P)) % P for a, b, _ in heads}
    require(len(old) == 2, "old labels")
    for a, b, sites in heads:
        t = -a*pow(b, -1, P) % P
        require(genuine(sites+[9, 10], u, v, 1, t), "old event")
    r = vanisher([10, 11, 12])
    newu = {x: u[x]*evaluate(r, x) % P for x in u}
    newv = {x: v[x]*evaluate(r, x) % P for x in v}
    newu[9], newv[9] = 4, 8
    extra = set()
    for a, b, sites in heads:
        t = (a*evaluate(r, 9)-newu[9])*pow(newv[9]-b*evaluate(r, 9), -1, P) % P
        require(t not in old | extra, "fresh distinct direction")
        extra.add(t)
        require(genuine(sites+[9, 10, 11, 12], newu, newv, 4, t), "new event")
    print("One erasure and two simultaneous replacements passed over F_97")


if __name__ == "__main__":
    check()
    controls()
