"""Exact higher-order tests in docs/research/proximity-gap/band-rank-orders.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial

N = 2**30
D = N//2-1
A = N-524287870+1
rho = Fraction(D, N)
a = Fraction(A, N)
u = a/rho


def plus(*args):
    out = defaultdict(int)
    for p in args:
        for key, c in p.items():
            out[key] += c
    return out


def scale(c, p):
    return {k: c*v for k, v in p.items()}


def times(*args):
    out = {(0, 0): 1}
    for p in args:
        new = defaultdict(int)
        for (i, j), b in out.items():
            for (k, l), c in p.items():
                new[i+k, j+l] += b*c
        out = new
    return out


def certificate(s):
    """Coefficients in d-1,j-1 of the small-cap difference times 4(s+2)!."""
    d = {(0, 0): 1, (1, 0): 1}
    j = {(0, 0): 1, (0, 1): 1}
    m = plus(d, scale(2, j))
    h = plus(d, j)
    H = times(*(plus(h, {(0, 0): i}) for i in range(1, s+1)))
    G = times(*(plus(d, {(0, 0): i}) for i in range(s+1)))
    mean = scale(Fraction(s, s+1), h)
    second = plus(scale(Fraction(s, s+2), times(h, h)),
                  scale(Fraction(s, (s+1)*(s+2)), h))
    z = plus(scale(u, m), {(0, 0): Fraction(1, 2)})
    twice = plus(scale(rho, times(z, z)), scale(-2*rho, times(z, mean)),
                 scale(rho-1, second), scale(-1, times(m, m)), scale(-1, m),
                 times(plus(scale(2, m), {(0, 0): 1}), mean))
    out = plus(times(G, plus(d, {(0, 0): s+1})), scale(2*(s+2), times(G, j)),
               scale(-2*(s+1)*(s+2), times(H, twice)))
    assert min(out.values()) >= 0
    return out


def check(s):
    # Full layers needed through m, and the short-layer test.
    assert D*(s+2) >= 1 and D**(s+1)*N > (D+1)**(s+2)
    assert (s+2)*A <= N+(s+1)*D
    assert 1 < u < Fraction(41, 40)
    p = certificate(s)
    # Evaluate the polynomial against the original finite sums on small inputs.
    for d, j in ((1, 1), (1, 2), (3, 4), (4, 3)):
        h, m = d+j, d+2*j
        upper = sum(comb(x+s-1, s-1)*(rho*(u*m-x+Fraction(1, 2))**2
                                       -(m-x)*(m-x+1))/2 for x in range(h+1))
        lower = Fraction(comb(d+s+1, s+2), 4)+Fraction(j*comb(d+s, s+1), 2)
        assert sum(c*(d-1)**b*(j-1)**e for (b, e), c in p.items()) == (
            4*factorial(s+2)*(lower-upper))
    if s <= 37:
        assert 4*A**(s+2) <= 5*N*D**(s+1)
    else:
        x = Fraction(1013, 1000)
        assert rho*x**(s+2) < Fraction(5, 4)
        assert (s+2)*a < (s+1)*rho*x+Fraction(5, 4)/x**(s+1)
        assert D >= 2000 and s+1 <= 41
        factor = Fraction(3, 2)-Fraction(120, 121)**(s+2)/4
        assert a**(s+2) < factor*rho**(s+1)
    print("order", s, "nonnegative coefficients", len(p), "other tests passed")


if __name__ == '__main__':
    assert all(A**(s+2) <= N*D**(s+1) for s in range(1, 28))
    for s in range(28, 41):
        check(s)
