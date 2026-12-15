#!/usr/bin/env python3
"""Exact integration lower bound for paley-integrated-mean.md."""
from argparse import ArgumentParser
from fractions import Fraction as F


a = F('.6567')
k = 4*(a-F('.5'))*(1-a)
b, c, theta = F('.60'), F('.67'), F('.35')
v, end = F('.82'), F('.864')


def weight(t):
    return 4*t-2-k


def reference(t):
    return F(1, 2) + k/(2*weight(t))


def truncate(x):
    den = 10**15
    return F((x*den).__floor__(), den)


def local(w, g, q):
    # Minimize w*y^2 + theta*(g-max(y,0))*clip(q+y-b,0,c-b) on [-1,1].
    points = sorted([F(-1), F(0), b-q, c-q, F(1)])
    lower = F(1)
    for left, right in zip(points, points[1:]):
        t = (left+right)/2
        if q+t < b:
            alpha, beta = 0, 0
        elif q+t > c:
            alpha, beta = 0, c-b
        else:
            alpha, beta = 1, q-b
        s = int(t > 0)
        A = w-theta*s*alpha
        B = theta*(g*alpha-s*beta)
        C = theta*g*beta
        assert A > 0
        x = max(left, min(right, -B/(2*A)))
        lower = min(lower,(A*x+B)*x+C)
    return lower


def main():
    delta = F('.000036431')
    cap = F('.614056')
    assert F('.215') < k < F('.216')
    assert cap+delta == F('.614092431')
    H = (1-cap)/2
    eta = (a-F('.5'))/H
    coeff = 2*eta-4*eta**2*H-4*eta**3*H/3
    assert 2*cap-1 > F('.477')**2
    assert F('.95')*coeff > 2/F('1.477')**2
    assert cap-F('.25')-k > F('.14')
    assert F('.05')*(6-8*a) >= theta*(c-b)
    assert F('.75')-delta/F('.14') > F('.7497')
    assert weight(a)>F('.41') and reference(a)<F('.762')
    # Integral of q0^2 on [a,1] from an antiderivative.
    t = (weight(1)-weight(a))/(weight(1)+weight(a))
    log_hi = 2*sum(t**(2*i+1)/(2*i+1) for i in range(48))+2*t**97/(97*(1-t*t))
    square = (1-a)/4+k*log_hi/8+k*k*(1/weight(a)-1/weight(1))/16
    assert square < F('.133')
    assert F('.133') < F('.365')**2
    assert delta / weight(a) < F('.010')**2
    assert F('.365')**2+2*F('.365')*F('.010')+F('.010')**2 + F('.0003') < F('.141')
    assert F('.7497')-F('.141') > F('.608')
    assert 2*F('.608')-a-F('.867') > F('-.325')
    assert F('.867')**2 > F('.75') and 2*F('.867') > 1
    assert theta <= 2*(F('.5')-F('.325'))
    # Grid of width 1/10000. On the last section the slope is constant.
    steps = 10000
    total = F(0)
    height = F(0)
    assert v < F('1.5')-a
    assert all((x*steps).denominator == 1 for x in (a,v,end))
    for i in range(int(a*steps),int(end*steps)):
        x, y = F(i,steps), F(i+1,steps)
        if x < v:
            g = max(F(0),truncate(1/(2*y)-reference(x)))
            height += g/steps
        else:
            g = -height/(end-v)
        low = min(local(weight(x),g,reference(z)) for z in (x,y))
        total += truncate(low)/steps
    assert height/(end-v) > reference(v)-1/(2*end)
    print('height =', height, 'integral lower bound =', total, float(total))
    assert total > delta


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
