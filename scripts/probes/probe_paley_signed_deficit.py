#!/usr/bin/env python3
"""Exact certificate for paley-signed-deficit.md."""
from argparse import ArgumentParser
from fractions import Fraction as F


a, b, c, theta = map(F, ('.6567','.555','.645','.46'))
k = 4*(a-F('.5'))*(1-a)
j = k-theta*a*(c-b)
half = F('.5')
step = F('.0001')


def w(t):
    return 4*t-2-k


def q0(t):
    return half+k/(2*w(t))


def logarithm(x):
    u = (x-1)/(x+1)
    assert 0 < u < 1
    return 2*sum(u**(2*i+1)/(2*i+1) for i in range(48))+2*u**97/(97*(1-u*u))


def local(t, extra=0):
    p, r = half/t, q0(t)
    costs = []
    for lo, hi, slope, intercept in ((0,b,0,0),(b,c,1,-b),(c,1,0,c-b)):
        A = w(t)+theta*(a*(c-b)-slope)
        B = -2*w(t)*r+theta*(p*slope-intercept)+extra
        C = w(t)*r*r+theta*(p*intercept-a*(c-b)*p*p)
        points = [lo, hi]
        if A > 0:
            points.append(max(lo,min(hi,-B/(2*A))))
        costs.extend((A*x+B)*x+C for x in points)
    return min(costs)


def check():
    R = F('.613995')
    delta = F('.614092431')-R
    H = (1-R)/2
    eta = (a-half)/H
    lower = 2*eta-4*eta**2*H-4*eta**3*H/3
    assert F('.94')*lower > 2/F('1.477')**2 and 2*R-1 > F('.477')**2
    assert R-F('.25')-k > F('.14')
    assert F('.06')*(6-8*a) > theta*(c-b) and 0 < j < F('.19')
    assert F('.75')-delta/F('.14') > F('.7493')
    assert w(a) > F('.41') and delta/w(a)<F('.016')**2
    u = logarithm(w(1)/w(a))
    assert (1-a)/4+k*u/8+k*k*(1/w(a)-1/w(1))/16 < F('.365')**2
    assert (1-a)/2+k*u/8 < F('.212')
    assert (1-a)*delta/w(a) < F('.010')**2
    assert F('.381')**2 + F('.0007') < F('.146')
    assert F('.7493')-F('.146') > F('.603')
    assert a-(a-F('.603'))/(1+c) > F('.624')
    assert F('.624')-a-F('.223') > F('-.26')
    assert 1/(half-F('.26'))*theta < 2
    last = F('.999')
    v = (w(last)-w(a))/(w(last)+w(a))
    assert 0 < v < 1
    tail_lo = (last-a)/2+k*(v+v**3/3+v**5/5)/4-F('.010')
    assert tail_lo > F('.1967')
    assert F('.624')+tail_lo - 1-F('.0007') > F('-.18')
    assert theta/(half-F('.18')) < F('1.5')
    assert 8*k*k/w(a)**3 + theta*(c-b)/a**3 < 7
    grid = [a+i*step for i in range(3434)]
    assert grid[-1]==1
    force = sum(w(x)*max(0,q0(x+step)-c)**2*step for x in grid if x<F('.8'))
    assert force > F('.000129') > delta
    sums = []
    for t in grid:
        value = local(t)
        if t >= F('.999'):
            assert local(t,half) >= value+j
        sums.append(F((value*10**15).__floor__(),10**15))
    bound = step*(sum(sums)-(sums[0]+sums[-1])/2) - step**2
    print('threshold force',float(force),'lower',bound,float(bound),'target',delta)
    assert bound > delta


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check()
