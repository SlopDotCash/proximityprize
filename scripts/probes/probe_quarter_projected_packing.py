"""Exact normalized volume lower bounds for the projected packing argument."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as F
from math import prod


def partitions(n, start=2):
    if n == 0:
        yield ()
    for k in range(start, n+1):
        for part in partitions(n-k, k):
            yield (k, *part)


def ratio(B):
    base = sum(b * prod(1-F(1, 3)**c for j, c in enumerate(B) if i != j)
               for i, b in enumerate(B)) / sum(B)
    return base


def check(N, m, size):
    w = F(124960, 1000000)
    assert 2*w < F(m,N)
    assert 2*F(2,3)*w < F(m,3*(N-2*m))
    if size == 12:
        cap = 2**16
        assert cap*6*(F(2,3)*w)**5 > 1
        assert 2*w*N + cap < m
    bounds = [(ratio(B), B) for B in partitions(size) if B != (2,)*6]
    ratio_min, B = min(bounds)
    score = N*size*w**(size-1)*ratio_min
    assert score > 1
    print(N,m,size,B,int(100000*score))


if __name__ == '__main__':
    for N,m,limit in ((2**29,2**27-1,11), (2**30,2**28-2,12),
                      (2**30,2**28-1,12), (2**30,2**28+1,12)):
        for s in range(2,limit+1):
            check(N,m,s)
