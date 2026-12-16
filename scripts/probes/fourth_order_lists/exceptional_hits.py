"""Remaining words at order four after counting regular agreement sites.

See exceptional-hits.md. The comparison combines the off-factor estimate,
small-degree factors and all other factors with many regular hits.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: exceptional_hits.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction
from math import prod

if __package__:
    from .codimension_two import BLS, N, PROFILES, cost, verify
else:
    from codimension_two import BLS, N, PROFILES, cost, verify


def factor_cost(degree, last, weight):
    # Per unit (kn/A)^4, for regular solutions. Last is the Y4 degree.
    if degree == 1:
        return 1
    def charge(u, b):
        j = u*degree + b*weight
        E = j-u-3*b
        M = prod(u+i*b for i in range(5))
        assert E >= u
        if last == 1:
            return Fraction(j*E**4, M)
        return Fraction(j*E**3*(E+4*(j+b)), M)
    return min(charge(10, b) for b in (0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 30, 50, 90, 180, 360))


def site_cost(weight):
    # Four coordinates with weights 1, 2, 3, 4 and one extra graph coordinate.
    j = weight+1
    beta = j-3
    return Fraction(j * beta**2 * (beta + 3*(j+1)), 24)


def bound(row, scale=10000):
    den, m, W, v, l, b, A, *_ = row
    k = N // den
    U, V = W//l, v//l
    cap, _ = cost(den, A, W, v, l, b, pinned=True)
    unit = Fraction(k*N, A)**4
    assert A >= k+1 and U >= 4
    # A uniform charge per unit derivative weight, after reserving the site cost.
    ratio = Fraction(k*(N-1), A-1)
    sites = site_cost(U)*ratio**3*N*scale/A
    # Upper bound the charge of any partition of U.
    assert all(site_cost(i)/i <= site_cost(U)/U for i in range(4, U+1))
    rate = (BLS-cap-sites) / unit / U
    assert rate > 0
    # Reserve a positive number of words on remaining factors.
    limit = {2: 5800, 4: 11600, 8: 23800, 16: 44800}[den]
    assert rate*1000 > limit
    residual = BLS-cap-sites-unit*U*Fraction(limit, 1000)
    assert residual >= 10**34
    table = {}
    for last in range(1, 5):
        for degree in range(last, 10):
            # The derivative weight lies between 4*last and 3*degree+last.
            weights = [w for w in range(4*last, min(U, 3*degree+last)+1)
                       if factor_cost(degree, last, w)*1000 <= w*limit]
            if weights:
                table[last, degree] = weights
    assert table[1, 2] == list(range(4, 8)) and table[2, 2] == [8]
    assert table[1, 3] == ([4, 5, 9, 10] if den == 2 else list(range(4, 11)))
    if den == 16:
        assert table[2, 3] == list(range(8, 12)) and table[3, 3] == [12]
        assert table[1, 4] == list(range(4, 14))
    print('1/'+str(den), 'residual', int(residual), 'off', -(-cap.numerator//cap.denominator),
          'sites', -(-sites.numerator//sites.denominator), 'allowance',
          (1000*rate.numerator)//rate.denominator, '/1000',
          'weight by last exponent and degree', table)
    return rate


if __name__ == '__main__':
    for profile in PROFILES:
        verify(*profile)
        bound(profile)
