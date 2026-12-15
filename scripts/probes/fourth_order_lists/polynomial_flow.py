"""Exact obstruction tests for polynomial order-four flows.

Run python3 scripts/probes/fourth_order_lists/polynomial_flow.py.
See docs/research/proximity-gap/polynomial-flow-lists.md.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from math import prod

if __package__:
    from .codimension_two import BLS, N, PROFILES, cost
    from .exceptional_hits import factor_cost, site_cost
    from .frobenius_jet import charges
    from .tilted_hilbert_slices import counts
else:
    from codimension_two import BLS, N, PROFILES, cost
    from exceptional_hits import factor_cost, site_cost
    from frobenius_jet import charges
    from tilted_hilbert_slices import counts


# denominator, uniform total degree, exceptional weights one degree higher,
# maximum derivative weight in the separate unrestricted-degree test
CASES = (
    (2, 3, (7, 8), 4),
    (4, 5, tuple(range(7, 19)), 4),
    (8, 6, (10, 11, 12), 5),
    (16, 9, tuple(range(12, 19)), 5),
)

# m, W, v, last exponent cap, additional bound, h, weight slope, grid size
PUNCTURED = (
    (7600, 4535, 10200, 1234, 10820, 21, 45, 1066366561),
    (7600, 6199, 13440, 1603, 15002, 25, 43, 1051942666),
    (7600, 7700, 17659, 1916, 18173, 28, 49, 1038896581),
    (7600, 9280, 23374, 2212, 21716, 31, 60, 1031931247),
)


def replacement_controls():
    # For g>=2t both sides are affine once g>=5t, with the same slope.
    for t in range(1, 1+max(W//(4*l) for _, _, W, _, l, *_ in PROFILES)):
        for g in range(5*t+1):
            epsilon = g-min(t, g//5)
            rank = sum(max(0, g-j) for j in range(2*t+1))
            assert rank <= (2*t+1)*epsilon
            if g >= 2*t:
                assert rank == (2*t+1)*(g-t)
        for D in (1, 10, N//2-1):
            for extra in (0, D//2, 3*t*D):
                dim = sum(max(0, t*D+extra+1-j*D) for j in range(2*t+1))
                assert dim >= (2*t+1)*(extra+1)


def check_mixture(den, A, k, wmax, paid, scale):
    # Recheck the exceptional-hit charge for factors of total degree <=2,
    # and the remaining factors with >=A/10000 regular hits.
    rate = Fraction({2: 58, 4: 116, 8: 238, 16: 448}[den], 10)
    for d in (1, 2):
        for last in range(1, d+1):
            for w in range(4*last, 3*d+last+1):
                assert factor_cost(d, last, w) <= rate*w
    assert all(site_cost(w)/w <= site_cost(wmax)/wmax for w in range(4, wmax+1))
    sites = Fraction(10000*N, A)*site_cost(wmax)*Fraction(k*(N-1), A-1)**3
    residual = BLS - paid - scale*rate*wmax - sites
    assert residual > 10**34
    print("den", den, "witnesses satisfying the alternative at least", int(residual))


def charge(d, w, alpha):
    """Upper bound in units of (kn/A)^4 from just the two jet degrees."""
    if d <= 2:
        return Fraction(1)
    pairs = [(1, 0), (8, 1), (4, 1), (2, 1), (1, 1), (w-3, 3*(d-1))]
    direct = min(
        Fraction(((d-1)*u+(w-3)*s)**4, prod(u+i*s for i in range(4)))
        for u, s in pairs
    )
    cheap = Fraction((d-1)**4, 8*(d+1))
    return max(alpha*direct, min(direct, cheap))


def punctured_cost(den, A, row):
    m, W, v, c, extra, h, b, n0 = row
    k = N//den
    hits = A-99
    L = m*hits-h*(hits-k+1)
    assert 0 < h < m and 5 <= k <= hits <= n0 < N and (k-1)*v < L
    assert max(2*W+v+1, (h+1)*max(v, W), 10+3*b) < BLS
    s0, s1, rank = counts(m, W, v, c, extra)
    source = L*s0-(k-1)*s1
    assert n0*rank < source <= (n0+1)*rank
    # Use N/hits in place of the smaller n0/hits in every incidence count.
    return sum(charges(den, hits, v, W, h, b, pinned=True))


def verify(profile, case, row):
    den, _, W, v, l, b, A, _, _, _ = profile
    expected, degree, excluded, weight = case
    assert den == expected
    k = N//den
    dmax, wmax = v//l, W//l
    assert degree+1 <= dmax and weight <= wmax
    assert max(k*dmax, 10*(dmax+wmax)) < BLS
    paid, _ = cost(den, A, W, v, l, b, pinned=True)
    alpha = Fraction(A, N)
    scale = (k/alpha)**4
    check_mixture(den, A, k, wmax, paid, scale)
    available = (BLS-paid)/scale
    assert available > 0

    # Sum a bound proportional to each factor's derivative weight.
    rates = {(d, w): charge(d, w, alpha)/w
             for d in range(1, degree+2) for w in range(4, max(4, 3*d)+1)}
    fails = [(d, w) for (d, w), rate in rates.items()
             if wmax*rate >= available]
    assert fails == [(degree+1, w) for w in excluded]
    worst = max(rate for pair, rate in rates.items() if pair not in fails)
    total = paid + scale*wmax*worst
    assert total < BLS

    # Alternatively sum a bound proportional to each factor's total degree.
    other = paid + scale*Fraction(128, 81)*(weight-3)**3*dmax
    assert other < BLS

    # Apply the first degree test or the pole test separately on each factor.
    Q = punctured_cost(den, A, row)
    prefix = Fraction(k*(N-1), A-1)**3
    site_rate = max((Q + Fraction(N*(w-2)**3, 600)*prefix)/w
                    for w in range(4, wmax+1))
    combined = paid + wmax*max(scale*worst, site_rate)
    assert combined + 10**36 < BLS
    print("den", den, "all degrees through", degree, "next-degree exceptions", excluded,
          "cap", -(-total.numerator//total.denominator),
          "alternative weight limit", weight, "cap", -(-other.numerator//other.denominator),
          "budget", BLS, "minimum restricted pole count", row[-1]+1,
          "combined cap", -(-combined.numerator//combined.denominator), flush=True)


if __name__ == "__main__":
    replacement_controls()
    assert len(PROFILES) == len(CASES) == len(PUNCTURED)
    for profile, case, row in zip(PROFILES, CASES, PUNCTURED):
        verify(profile, case, row)
