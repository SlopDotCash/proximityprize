#!/usr/bin/env python3
"""Exact replay of the graded/class-cap MCA profiles (no third-party packages).

All arithmetic uses integers or Fraction. This is an independent diagnostic,
not a substitute for the Lean certificate. The A-1 tests concern these fixed
shapes and incidence cuts only, not the optimal MCA threshold.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import prod

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128


def below(t, bound):
    """Count (a,b) with a+b<=t and a+2b<bound, in closed form."""
    s = min(bound, 2*t+1)
    return (s-s//2)*(s//2+1) - max(s-t, 0)*max(s-t-1, 0)//2


@lru_cache(None)
def grade(m, w, t):
    return sum(min(
        below(t, max(w+m-z-t, 0))-below(t, max(w-z-t, 0)),
        below(t, w+1)-below(t, max(w-z, 0))) for z in range(w+m))


def dimensions(k, a, m, w, caps):
    """Closed count, checked against literal enumeration of jet exponents."""
    d = k-1
    assert len(caps) == w//2+1
    assert all(x >= y for x, y in zip(caps, caps[1:]))
    assert d*caps[0] <= m*a
    dim = moment = direct = direct_moment = 0
    for b, cap in enumerate(caps):
        for t in range(cap+1):
            q = min(t-b, w-2*b)+1 if b <= t else 0
            location = q*(m*a-d*t+2*b)+q*(q-1)//2
            dim += location
            moment += t*location
            for first in range(q):
                width = m*a+first+2*b-d*t
                # The last included x has specialization weight m*a-1.
                x = width-1
                y0 = t-first-b
                assert x+y0*d+first*(d-1)+b*(d-2) == m*a-1
                direct += width
                direct_moment += t*width
    assert (dim, moment) == (direct, direct_moment)
    rank = sum(grade(m, w, t) for t in range(caps[0]+1))
    row_moment = sum(t*grade(m, w, t) for t in range(caps[0]+1))
    assert dim > N*rank
    height = max(caps[0], (moment-N*row_moment)//(dim-N*rank))
    margin = (height+1)*(dim-N*rank)-moment+N*row_moment
    assert margin > 0
    assert height*(dim-N*rank)-moment+N*row_moment <= 0
    return height, dim, rank, margin


def charges(k, a, height, cut):
    q = Fraction
    factor = q(N-cut+1, a-cut+1)*q((N-k+1)*(N-k+2), (a-k+1)*(a-k+2))
    c3 = height*factor
    c2 = 3*(1+2*k*height)*factor + q((N-cut)*(N-k+1)*(N-k+2), (cut-k+1)*(cut-k+2))
    units = []
    for order in range(2):
        def incidence(threshold):
            return prod(q(N-k+j+1, threshold-k+j+1) for j in range(order))
        units.append((height*(2*k)**(order+1)+(order+1)*(1+2*k*height)*(2*k)**order)
                     *q(N-cut+1, a-cut+1)*incidence(a)
                     +(N-cut)*(2*k)**order*incidence(cut))
    def ceil(value):
        return -(-value.numerator//value.denominator)
    return tuple(map(ceil, (c3, c2, max(units))))


def payment(k, height, caps, coeffs):
    c3, c2, low = coeffs
    top = 0
    for step, ceiling in enumerate(caps[:-1]):
        t = max(ceiling-step, 0)
        jet = 1+2*k*max(t-1, 0)
        top += c3*jet**3+c2*t*jet**2
    return height+top+low*sum(t*t for t in range(caps[0]+1))


# rate, agreement, multiplicity, derivative band, incidence cut, caps,
# expected H, expected scalar surplus, expected payment.
PROFILES = [
    (4, 497946128, 41, 25, 281656683, [75]*9+[74]*4,
     1388, 30761890, 154074796264723148343290636055710932114),
    (8, 335367559, 39, 29, 146427284, [96]*9+[95]*3+[94]*3,
     1869, 491079616, 154071801306734754343836319668170934869),
    (16, 227022110, 38, 33, 77471782, [127]*3+[126]*7+[125]*3+[124]+[123]*3,
     2257, 2701809663, 154085886772740544174368373423725515569),
]


def main():
    # Exhaustive small-boundary count check, including empty and saturated slices.
    for t in range(24):
        for bound in range(2*t+5):
            brute = sum(a+2*b < bound for b in range(t+1) for a in range(t-b+1))
            assert below(t, bound) == brute
    for rate, a, m, w, cut, caps, expected_h, expected_margin, expected_cost in PROFILES:
        k = N//rate
        h, dim, rank, margin = dimensions(k, a, m, w, caps)
        coeffs = charges(k, a, h, cut)
        cost = payment(k, h, caps, coeffs)
        assert (h, margin, cost) == (expected_h, expected_margin, expected_cost)
        assert cost <= BUDGET
        previous_h, _, _, _ = dimensions(k, a-1, m, w, caps)
        previous_cost = payment(k, previous_h, caps, charges(k, a-1, previous_h, cut))
        assert previous_cost > BUDGET
        print(f"rate=1/{rate} safe={N-a} first_failure_floor={N-a+1}")
        print(f"  H={h} source_columns={dim} row_rank_bound={rank} scalar_surplus={margin}")
        print(f"  coefficients={coeffs} exception_charge={cost}")
        print(f"  budget_slack={BUDGET-cost}; fixed-profile A-1 charge={previous_cost}")
    print("PASS: exact profiles, independent source counts, boundary checks")


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    main()
