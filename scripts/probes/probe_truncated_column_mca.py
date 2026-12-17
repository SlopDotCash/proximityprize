#!/usr/bin/env python3
"""Exact replay of TruncatedColumnMca; integers and rational arithmetic only.

The prefix calculation and the direct monomial/block enumeration are independent.
Neither this program nor its optimization is used as a Lean proof oracle.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import prod

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P // 2**128


@dataclass(frozen=True)
class Profile:
    rate: int
    agreement: int
    multiplicity: int
    weight: int
    degree: int
    height: int
    intermediate: int
    rank: int
    source: int
    cubic: int
    quadratic: int
    lower: int
    old_safe: int


PROFILES = (
    Profile(4, 499181849, 35, 21, 64, 2723, 279157308, 50089,
            54142895938560, 119776, 197394932782690,
            29707935815872680761514, 574553030),
    Profile(8, 336094236, 37, 27, 91, 2357, 145622773, 82776,
            89883809772295, 248759, 206624993115595,
            11575165790521947494912, 737616470),
    Profile(16, 227406852, 36, 31, 119, 2865, 76762027, 96425,
            104830701799248, 747727, 311916046142229,
            6448839972361979361816, 846304254),
)


def below(t, bound):
    """The closed count used by SecondOrderBlockCounts.countBelow."""
    q = min(bound, 2*t+1)
    return (q-q//2)*(q//2+1) - max(q-t, 0)*max(q-t-1, 0)//2


def prefix_counts(c):
    k = N//c.rate
    cutoff = c.multiplicity*c.agreement
    natural = cutoff//(k-1)
    r = 0
    for t in range(natural+1):
        for z in range(c.weight+c.multiplicity):
            rows = (below(t, max(c.weight+c.multiplicity-z-t, 0))
                    - below(t, max(c.weight-z-t, 0)))
            cols = below(t, c.weight+1) - below(t, max(c.weight-z, 0))
            r += min(rows, cols)
    source = loss = prefix = 0
    for t in range(c.degree+1):
        count = below(t, c.weight+1)
        width = max(cutoff-(k-1)*t, 0)
        source += count*width
        loss += prefix*width
        prefix += count
    return r, source, loss


def enumerate_counts(c):
    """Enumerate derivative monomials and actual origin blocks, without below()."""
    k = N//c.rate
    cutoff = c.multiplicity*c.agreement
    blocks = {}
    source = loss = 0
    for b in range(c.weight//2+1):
        for a in range(c.weight-2*b+1):
            for t in range(a+b, (cutoff-1)//(k-1)+1):
                width = cutoff-(k-1)*t
                if t <= c.degree:
                    source += width
                    loss += (t-a-b)*width
                # Larger x has no low-contact rows; do not enumerate width ~ 10^10.
                for x in range(min(width, c.multiplicity+a+2*b)):
                    key = t, x-a-2*b
                    blocks[key] = blocks.get(key, 0)+1
    r = 0
    for (t, shift), cols in blocks.items():
        rows = 0
        for error in range(t+1):
            lo = max(0, -shift-t-2*error)
            hi = min(t-error, c.multiplicity-1-shift-t-2*error)
            rows += max(0, hi-lo+1)
        r += min(rows, cols)
    return r, source, loss


def coefficients(c, height=None):
    k = N//c.rate
    a, ell = c.agreement, c.intermediate
    h = c.height if height is None else height

    def incidence(threshold, order):
        return prod(Fraction(N-k+j+1, threshold-k+j+1) for j in range(order))

    factor = Fraction(N-ell+1, a-ell+1)*incidence(a, 2)
    cubic = h*factor
    quadratic = 3*(1+2*k*h)*factor + (N-ell)*incidence(ell, 2)
    lower = max(
        (h*(2*k)**(r+1)+(r+1)*(1+2*k*h)*(2*k)**r)
        * Fraction(N-ell+1, a-ell+1)*incidence(a, r)
        + (N-ell)*(2*k)**r*incidence(ell, r) for r in range(2))
    ceil = lambda q: -(-q.numerator//q.denominator)
    return tuple(map(ceil, (cubic, quadratic, lower)))


def payment(c, height=None):
    h = c.height if height is None else height
    k = N//c.rate
    cubic, quadratic, lower = coefficients(c, h)
    return (h + sum(cubic*(1+2*k*(t-1))**3
                    + quadratic*t*(1+2*k*(t-1))**2
                    for t in range(c.degree-c.weight//2+1, c.degree+1))
            + lower*sum(t*t for t in range(c.degree+1)))


def main():
    for c in PROFILES:
        r, source, loss = prefix_counts(c)
        assert (r, source, loss) == enumerate_counts(c)
        assert (r, source) == (c.rank, c.source)
        surplus = source-N*r
        assert surplus > 0
        assert c.height == loss//surplus
        margin = (c.height+1)*surplus-loss
        assert margin > 0
        assert c.height*surplus-loss <= 0  # This profile needs the reported height.
        assert coefficients(c) == (c.cubic, c.quadratic, c.lower)
        bill = payment(c)
        assert bill <= BUDGET
        # The omitted degrees matter: with the same support and height, charge
        # the natural degree instead, as the old assembly did.
        natural = c.multiplicity*c.agreement//(N//c.rate-1)
        assert c.degree < natural
        from dataclasses import replace
        assert payment(replace(c, degree=natural)) > BUDGET
        # Precise limitation: the next integer fails THIS fixed sufficient test.
        next_c = replace(c, agreement=c.agreement-1)
        nr, ns, nl = prefix_counts(next_c)
        next_height = nl//(ns-N*nr)
        assert payment(next_c, next_height) > BUDGET
        print(f'rate=1/{c.rate} safe={N-c.agreement} '
              f'first_failure_floor={N-c.agreement+1} '
              f'gain={N-c.agreement-c.old_safe} '
              f'degree={c.degree} natural_degree={natural} '
              f'scalar_slot_margin={margin} exception_bill={bill} '
              f'budget_slack={BUDGET-bill}')
    print('PASS: independent exact counts, scalar slots, charges, and fixed-profile limits')


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    main()
