#!/usr/bin/env python3
"""An integer certificate for the operator bound in paley-two-profile.md."""
from argparse import ArgumentParser
from bisect import bisect_left
from itertools import accumulate

SCALE = 10**11
L = 1024
R, W = 87833, 100000


def floats(d):
    # Proposal only. There is no floating-point arithmetic in verify.
    n = len(d)
    neg = [-x for x in d]
    heads = [0.0] + list(accumulate(d))
    tails = list(reversed([0.0] + list(accumulate(x*x for x in reversed(d)))))

    def optimize(z):
        f = (z - 0.25) / z**2
        lo, hi = 0.25, 2.0
        for _ in range(48):
            t = (lo + hi) / 2
            k = bisect_left(neg, -t)
            if k + tails[k]/t**2 > n*f:
                lo = t
            else:
                hi = t
        a = (heads[k]-k*t/2+tails[k]/(2*t))/n
        return t, z*(a+t*f/2)

    return optimize, heads[-1]/n


def propose():
    d = [1.0] * L
    for _ in range(11):
        opt, mean = floats(d)
        prev = mean/2
        d = [1.0] * (L//2)
        for j in range(L//2, L):
            value = opt((j+1)/L)[1]
            d.append(min(d[-1], (value-prev)*L/mean))
            prev = value
    opt, _ = floats(d)
    return ([round(x*SCALE) for x in d],
            [round(opt((j+0.5)/L)[0]*SCALE) for j in range(L//2, L)])


def verify(h, thresholds):
    assert len(h) == L and L > 0 and L % 2 == 0
    assert len(thresholds) == L//2
    assert h[:L//2] == [SCALE] * (L//2)
    assert all(type(x) is int and x > 0 for x in h + thresholds)
    assert all(x >= y for x,y in zip(h,h[1:]))
    assert 2*h[-1] >= SCALE and max(thresholds) <= 2*SCALE
    assert W*sum(h) <= R*L*SCALE
    for j, t in enumerate(thresholds, L//2):
        # N = 2*t*L*A when d and the dual parameter are both scaled by SCALE.
        N = sum(2*t*x-t*t if x >= t else x*x for x in h)
        A = 4*W*N - 8*R*t*L*h[j]
        B = 4*W*t*t*L - 8*R*t*(sum(h[:j])-j*h[j])
        C = -W*t*t*L
        for k in (j, j+1):
            assert A*k*k+B*k*L+C*L*L <= 0, (j,k)
        if A < 0 and -2*A*j <= B*L <= -2*A*(j+1):
            assert B*B-4*A*C <= 0, j
    print(f'{L//2} intervals and the initial half checked, squared bound {R*R}/{W*W}')


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    verify(*propose())
