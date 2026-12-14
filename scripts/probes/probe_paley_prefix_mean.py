#!/usr/bin/env python3
"""Exact numerical comparisons in paley-prefix-mean.md."""
from argparse import ArgumentParser
from fractions import Fraction as F


def log_bounds(x):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    y = 2*sum(z**(2*i+1)/(2*i+1) for i in range(48))
    return y, y+2*z**97/(97*(1-z*z))


def check():
    a, r, delta = map(F, ('.6567', '.614091', '.0000015'))
    half = F(1, 2)
    k = 4*(a-half)*(1-a)
    h = (1-r)/2
    eta = (a-half)/h
    lower = 2*eta-4*eta**2*h-4*eta**3*h/3
    assert lower > F('.977') and 2*r-1 > F('.477')**2
    assert 2/F('1.477')**2 < F('.917') < F('.95')*lower
    assert r-F('.25')-k > F('.14') and F('.75')-delta/F('.14') > F('.749')
    assert F('.614092431') < r + delta
    for lo, hi, gap, weight, cutoff, sign in (
        ('.73', '.745', '.02', '.7', '.62', 1),
        ('.825', '.84', '.01', '1.08', '.61', -1),
    ):
        x, y, diff, w, c = map(F, (lo, hi, gap, weight, cutoff))
        t = y if sign == 1 else x
        assert sign*((2*t-1)/(4*t-2-k)-c) > diff
        assert 4*x-2-k > w and (y-x)*w*diff**2 > delta
    assert 6-8*a > F('.74') and 28*F('.05')*F('.74') > 1
    assert 4*a-2-k > F('.41')
    assert (F('.00087')-delta*F('28'))**2 > (F('.84')-a)*delta/F('.41')
    x = F('.73')
    gap = log_bounds(x/a)[0]/2 - (x-a)/2 - k*log_bounds((4*x-2-k)/(4*a-2-k))[1]/8
    assert a < x < F('.84') < F('1.5')-a
    assert gap > F('.00179')
    assert -x+(2*x-1)*F('.749') > F('-.4')
    assert 2*F('.01')*(F('.00179')-F('.00087'))/10 > delta
    print('All rational comparisons passed for T <= 0.614091 + 2e')


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check()
