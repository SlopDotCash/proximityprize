#!/usr/bin/env python3
"""Exact arithmetic for the linear quarter-rate MCA transfer to rational sections."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as F
from math import ceil

from probe_quarter_list_uniform_length import (
    content_and_order, dual_proposal, rank, source, upper_sqrt,
)

R = F(1, 4)
EXCESS = F(1, 1000)
S = R*2 - F(2, 10**9)
U = F(85, 10**8)
LIST_S = F(499996, 10**6)
H0 = 2**13
H1 = 2**80
D0 = 3*H0*19**2
ETA = F(1, 2**15)


def check(s, r, tau, u, eta):
    primary = 8*s
    sig = upper_sqrt(R-s*s+eta, 10**15)
    assert sig*sig >= R-s*s+eta and s*s < R
    assert (H0+1)*(source(primary, 2)-rank(8, 2)) > 19*rank(8, 2)
    assert int(primary/R) == 15

    def order_floor(w, v, h):
        inc = rank(r, h-v)-rank(r-1, h-v)
        assert inc*100 >= r*r
        return (source(r*s, h)-source(r*s-w, h-v)-rank(r, h)+rank(r, h-v))/inc-tau

    def local_rows(a, b, w):
        orders = tuple(range(1, b+2))
        e = w-R
        rows = [tuple(max(0, o*o-o-1) for o in orders)]
        bounds = [a*w+b*e-a*b*R]
        for j in range(a+1):
            local = [content_and_order(o, a, j) for o in orders]
            f = 1 if j == a else s
            rows.append(tuple(c+f*q for c, q in local))
            bound = e-j*R+20*u
            if j < a:
                bound += sig*max(q for _, q in local)/2
            bounds.append(bound)
        rows.append(orders)
        bounds.append((s+e+20*u+(1-s)*a/2+sig*(b+1))/(s+(1-s)/2))
        return rows, bounds

    def linear_margin(a, b):
        left = b*R+(EXCESS if (a, b) == (4, 5) else 0)
        right = (b+1)*R
        bounds = []
        for j in range(2, 8):
            bounds.append(lambda w, j=j: (j*(j+1)+1+a*w+b*(w-R)-a*b*R)/(2*j))
        if a == 3 and b <= 5:
            # Squarefree cubic discriminant or the split cubic's vertical content.
            bounds.append(lambda w: max((3+4*(w-R)-6*R)/2,
                                        (w-R+20*u+w-4*R+sig*(b+1)/2)/s))
        if b <= 5:
            rows, limits = local_rows(a, b, (left+right)/2)
            coeff, bias = dual_proposal(rows, limits)
            assert bias >= 0 and all(c >= 0 for c in coeff)
            assert all(bias+sum(c*z[j] for c, z in zip(coeff, rows)) >= j+1
                       for j in range(b+1))
            bounds.append(lambda w: bias+sum(c*v for c, v in zip(coeff, local_rows(a, b, w)[1])))
        caps = [r*j//50 for j in (1, 3, 8, 16, 20, 25, 27, 30, 32, 35, 40)]
        return max(min(order_floor(w, 1, h)-bound(w) for w in (left, right))
                   for h in caps for bound in bounds)

    quad = max(min(order_floor(w, 2, h)-1-(w-R+20*u)/s-(4*w+2)*sig/(2*s)
                   for w in (2*R, primary)) for h in (r*i//25 for i in range(1, 25)))
    margins = [linear_margin(a, b) for b in range(1, 16) for a in range(b)]
    assert quad > F(2, 5) and min(margins) > F(7, 10000)
    print(f"s={s} order={r} quadratic margin={float(quad):.8f} "
          f"linear intervals={len(margins)} minimum margin={float(min(margins)):.8f}")
    for w in (5*R, 5*R+EXCESS):
        ell = w-5*R
        z = order_floor(w, 1, r//2)
        t = 9*ell+15-5*z
        bad = 2*t+2*ell
        assert 2*(1-t) > 3*(w-R)-6*R  # cubic invariant
        assert z > (w-R+20*u+ell+sig*6/2)/s  # split quartic
        pole = ell+u+2*R-s+bad
        assert 3*(1-bad-(2*R+ell+u)) > w+6*pole
        if u == 0:
            assert bad+2*ell <= F(28, 10**8)
            assert 3*(bad+2*ell) <= U
            assert 1-bad > 2*R+3*ell
        else:
            assert 7*t+12*ell < F(16, 10000)
        print(f"  excess={ell} T<={float(t):.11g} bad+2ell<={float(bad+2*ell):.11g} "
              f"exceptions<={float(7*t+12*ell):.11g}")


def main():
    r = 10**9
    tau = F(1, r)
    check(S, r, tau, 0, ETA)
    assert (H1+1)*tau*r*r/100 > (H0+19)*(r+1)*r*(r+1)//2+2*r*40*r*r
    assert (2*r+1)*(r+1)*5+(2*r+1)*2*(r+1) < 40*r*r
    assert H1//H0*19 >= 2*r
    assert S-F(28, 10**8)-U >= LIST_S+3*U
    check(LIST_S, 10**7, 0, U, F(2, 10**6))
    large = 10**9
    assert 15*(2*10**7) < large
    assert 2*U+F(1, large-19**2) < F(2, 10**6)
    extra = F(16, 10000)+F(1, 10000)
    coefficient = 80*extra+F(10, 10000)
    assert max(2*coefficient, 20*extra) < (1-extra)/2
    m = ceil(9*S/(2*ETA))
    b = ceil(m*S/R)
    h = ceil(b*R*(m+1)/(m*ETA-3*S))
    assert b < 2**18
    occupancy = 2*(h+6*b*h)
    discarded = 4*20*D0+H0
    curve = 2*D0*(H1//H0)
    harmonic = H0+2*D0+32*D0+1+(2*large+15)
    full = H0+6*H0*19+2*(discarded+max(16, occupancy, curve, harmonic))
    assert full < 2**94
    print(f"Total coefficient {full} < 2^94, safe errors at 2^30: {int((1-S)*2**30)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
