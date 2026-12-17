#!/usr/bin/env python3
"""Integer and rational bounds for mca-sampling-capacity.md.

All certificate inequalities use outward rounding. The displayed logarithms
are diagnostic only. No enumeration of field elements or messages is used.
"""

from fractions import Fraction as Q
from functools import cache
from math import ceil, isqrt, log2, prod

BLS = 154095187621958656428822154526901524485
LOSS = 2**91
SCALE = 2**96


def upper(x: Q) -> Q:
    return Q(ceil(x * SCALE), SCALE)


def root_up(x: Q) -> Q:
    return Q(isqrt(ceil(x * SCALE**2)) + 1, SCALE)


@cache
def exponential(x: Q) -> Q:
    """Use exp(x) <= (1-x/2^40)^(-2^40), rounding up at each square."""
    assert x < 2**40
    v = upper(1 / (1 - Q(x, 2**40)))
    for _ in range(40):
        v = upper(v*v)
    return v


def deck_bound(lo: Q, hi: Q, limit: Q) -> None:
    # For fixed g/m = h the side-four estimate increases in 1/D.
    # It is enough to test the first allowed multiple above each endpoint.
    for power in range(-22, 2):
        h = Q(2)**power
        d = h*ceil(lo/h)
        if d >= hi:
            continue
        # In y=1/D the coefficients of y and y^2 are positive.
        assert Q(256, 3) - 46*h >= 0 or h >= hi
        q = h/d
        assert 256/d * (1+2*q)/3 + 23*(1-q)**2 <= limit, (d, h)


def stationary() -> None:
    # The upper-degree interval excludes D=2.
    unit = Q(1, 2**22)
    deck_bound(Q(8, 5), Q(13, 8), Q(77))
    deck_bound(Q(13, 8), Q(2), Q(401, 5))
    deck_bound(2+unit, Q(3), Q(66))
    for power in range(-22, 1):
        q = Q(2)**(power-1)
        assert 128*(1+2*q)/3 + 23*(1-q)**2 <= 95
    # A moving map has either a common quotient of degree at most d/3
    # or one of degree d/2. Below D=2, the latter's grid deck order
    # cannot be larger than m/8.
    assert Q(160, 3)+2 < 56
    assert 80*(Q(1, 3)+Q(2, 3)*Q(5, 32)+Q(23, 256))+Q(1, 2) < 56
    assert Q(128, 2)+2 <= 66
    assert 32 * 81 * 2**17 <= 2**29
    assert 32 * (80**2+1) * 2**17 <= 2**35
    assert (2*2**30 + (2*80+4)*2**59)*2**17 < LOSS
    print("Deck bounds and interpolation charges passed")


def variance_factor(a: Q, eb: Q, t: Q, s: Q, r: int) -> Q:
    # e^x-1 lies between x and e^b-1 on the relevant interval.
    def f(v: Q) -> Q:
        return v/(1+v)**2

    factor = r + s/64
    v = min(f(t*a), f(t*(eb-1)))
    if v:
        assert Q(22, 7)/8 < Q(627, 1000)**2
        factor = min(factor, Q(627, 1000)*Q(33, 64)*root_up(s/v))
    return upper(factor)


def segment(a: Q, b: Q, row: tuple[Q, Q, Q, int]) -> Q:
    """Upper bound on ell times the integrand throughout [a,b]."""
    low, high, moment, r = row
    eb = exponential(b)
    # The proof permits any positive tilt at most one. Try several
    # elementary choices and keep the best certified upper bound.
    tilts = {min(Q(1), 1/(2*b))}
    if b >= 1:
        for c in (Q(1), Q(11, 10), Q(6, 5)):
            tilts.add(min(1/(1+exponential(b/2)), c/(eb-1)))
    bounds = []
    for raw in tilts:
        t = Q(int(10000*raw), 10000)
        assert 0 < t <= 1
        sharp = eb*t**2 <= (1-t)**2
        factor = variance_factor(a, eb, t, high, r)

        def endpoint(x: Q) -> Q:
            # Convexity in x. Use S=r+s/2, ell=r+s/64, R=r+1.
            lin = x*(t/2-Q(1, 64))
            value = exponential(max(low*lin, high*lin))/t
            value *= max(Q(1), exponential(-(1-t)*x)/t)**r
            if sharp:
                j = upper((1+t*(exponential(x)-1))*exponential(-t*x))
                # For the fractional exponent use the secant from 0 to 1.
                value *= j**int(moment) * (1+(moment % 1)*(j-1))
            else:
                value *= exponential(moment*x**2/8)
            return upper(value*factor)

        bounds.append(max(endpoint(a), endpoint(b)))
    return min(bounds)


def integral(name: str, low: int, high: Q, moment: Q, r: int, bits: int,
             steps: int = 100) -> None:
    row = (Q(low), Q(high), Q(moment), r)
    assert 2*r <= high and high <= 2*(r+1)
    total = sum(segment(Q(i, steps), Q(i+1, steps), row)
                for i in range(4*steps)) / steps
    # Tail from 4 to infinity by the logarithmic derivative bound.
    total += segment(Q(4), Q(4), row) / (
        (1-exponential(Q(-4)))**(r+1) * (Q(low, 64)-1))
    labels = ceil(total * 2**bits) + LOSS
    print(f"{name} <= {labels} labels ({log2(labels):.5f} bits)")
    assert labels < BLS


def large_degree() -> None:
    # r <= 42, d >= 3m. The sequential bound decreases in d.
    bound = prod(Q(128+3*j, 4+3*j) for j in range(43))
    assert ceil(2**35 * bound) + LOSS < 2**115
    print("Sequential bound passed")


if __name__ == "__main__":
    stationary()
    large_degree()
    integral("8/5 through 13/8, fixed", 128, 160, 77, 79, 29)
    integral("13/8 to 2, fixed", 128, Q(7877, 50), Q(401, 5), 78, 29)
    integral("8/5 to 2, moving", 128, 160, 56, 79, 35)
    integral("2 through 3, moving or above 2", 85, 128, 66, 63, 35)
    integral("2, response moment <= 95", 128, 128, 95, 63, 29)
