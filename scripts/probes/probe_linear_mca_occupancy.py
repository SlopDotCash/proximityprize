#!/usr/bin/env python3
"""Rational endpoint checks for the challenge-weighted MCA proof.

The coefficient inequalities are those of the uniform first-order list proofs.
Here the variance allowance is fixed independently of any list size.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil, floor

from probe_half_list_coefficient_derivatives import content_and_order, dual_proposal
from probe_half_list_uniform_length import source as half_source
from probe_linear_contact_quotient import rank
from probe_sixteenth_list_quotient_jets import upper_sqrt

ETA = F(1, 2**15)
H0 = 2**13
H1 = 2**38
JET = 19
ORDER = 425
CASES = ((2, F(181, 256), 11, 10), (8, F(3533, 10000), 6, 8), (16, F(2499, 10000), 5, 15))


def check(den, s, first_order, high):
    rate = F(1, den)
    primary = first_order * s
    sigma = upper_sqrt(rate - s*s + ETA)
    assert s*s < rate < s and sigma*sigma >= rate - s*s + ETA

    def source(w, h):
        return 2 * rate * half_source(w / (2 * rate), h)

    def surplus(w, mean, v, h):
        r = ORDER
        return (source(r*s, h) - source(r*s-w, h-v) - rank(r, h) + rank(r, h-v)
                - (rank(r, h-v) - rank(r-1, h-v)) * mean)

    def ordinary_bound(w, v):
        return 1 + (w-rate)/s + (w/rate+v)*sigma/(2*s)

    def ordinary(v, left):
        return max(min(surplus(w, ordinary_bound(w, v), v, h) for w in (left, primary))
                   for h in range(v, ORDER, 2))

    def linear_data(a, b, w):
        orders = range(1, b+2)
        e = w-rate
        rows = [tuple(max(0, o*o-o-1) for o in orders)]
        rhs = [a*w+b*e-a*b*rate]
        for j in range(a+1):
            pairs = [content_and_order(o, a, j) for o in orders]
            scale = 1 if j == a else s
            rows.append(tuple(h+scale*q for h, q in pairs))
            cost = e-j*rate
            if j < a:
                cost += sigma*max(q for _, q in pairs)/2
            rhs.append(cost)
        rows.append(tuple(orders))
        rhs.append((s+e+(1-s)*a/2+sigma*(b+1))/(s+(1-s)/2))
        return rows, rhs

    def interval(a, b, left, right):
        # Floating point proposes multipliers. Check the actual inequalities over Q.
        mid = (left+right)/2
        rows, rhs = linear_data(a, b, mid)
        coeffs, intercept = dual_proposal(rows, rhs)
        assert intercept >= 0 and all(c >= 0 for c in coeffs)
        for o in range(1, b+2):
            assert intercept + sum(c*row[o-1] for c, row in zip(coeffs, rows)) >= o

        def mean(w):
            _, values = linear_data(a, b, w)
            return intercept + sum(c*u for c, u in zip(coeffs, values))

        h = max(range(1, ORDER, 2), key=lambda z: surplus(mid, mean(mid), 1, z))
        minimum = min(surplus(w, mean(w), 1, h) for w in (left, right))
        if minimum >= 1:
            return 1, minimum
        assert right-left > F(1, 1000000)
        cl, ml = interval(a, b, left, mid)
        cr, mr = interval(a, b, mid, right)
        return cl+cr, min(ml, mr)

    assert floor(primary/rate) <= JET
    c0 = rank(first_order, 2)
    assert (H0+1)*(source(primary, 2)-c0) > c0*JET
    assert floor(ORDER*s/rate) <= 1700
    broad = ordinary(2, 2*rate), ordinary(1, high*rate)
    narrow = [interval(a, b, b*rate, (b+1)*rate)
              for b in range(1, high) for a in range(b)]
    least = min(*broad, *(margin for _, margin in narrow))
    assert least >= 2
    assert (H1+1)*2 > (H0+JET)*(ORDER+1)*ORDER*(ORDER+1)//2

    m = ceil(9*s/(2*ETA))
    degree = ceil(m*s/rate)
    assert degree < 2**18 and m*ETA > 3*s
    height = ceil(degree*rate*(m+1)/(m*ETA-3*s))
    assert (height+1)*(m*ETA-3*s) > degree*rate*(m+1)
    occupancy = 2*(height+6*degree*height)
    embedding = 3*H0*JET**2
    assert H1 % H0 == 0 and (H1//H0)*JET >= 1700
    curve = 2*embedding*(H1//H0)
    discarded = (JET+1)*2*embedding + H0 + (JET+1)*2*embedding
    order_zero = H0+6*H0*JET
    total = order_zero + 2*(discarded + max(occupancy, curve, 16))
    assert total < 2**55
    print(f"1/{den} agreement={s} broad={tuple(map(floor, broad))} "
          f"intervals={sum(c for c, _ in narrow)} minimum={floor(least)} "
          f"m={m} B={degree} H={height} C={total}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for case in CASES:
        check(*case)
