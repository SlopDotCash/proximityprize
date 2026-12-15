#!/usr/bin/env python3
"""Exact arithmetic and small sampling controls for average-involution-list.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def falling(n, j):
    return prod(n - i for i in range(j)) if j <= n else 0


def sampling_control():
    # Include many maps that are not projectivities. The moment argument needs
    # only a small family of matchings and samples taken without replacement.
    n, a, j = 12, 7, 3
    maps = [tuple(zip(left, right)) for left in combinations(range(n), 4)
            for right in [sorted(set(range(n)) - set(left))[:4]]]
    samples = [set(x) for x in combinations(range(n), a)]
    maxima = [1] * len(samples)
    for pairs in maps:
        assert len(set(sum(pairs, ()))) == 2*len(pairs)
        hits = [sum(x in s and y in s for x, y in pairs) for s in samples]
        assert sum(falling(x, j) for x in hits) == falling(4, j) * comb(n-2*j, a-2*j)
        maxima = list(map(max, maxima, hits))
    assert sum(falling(x, j) for x in maxima) <= len(maps) * falling(4, j) * comb(n-2*j, a-2*j)
    assert sum(maxima) > len(samples) * 4 * Q(a, n)**2  # independence would be wrong
    print('adaptive example', len(maps), 'matchings, mean maximum', Q(sum(maxima), len(samples)))


def verify():
    n, N, T, j = 2**30, 2**24, 1571839, 512
    assert 6**16 >= 16*5**16 and 6**j >= n**4 * 5**j
    assert 3143679 // 2 == T
    for d, uniform, sharper, cap, improvement in zip(
            (2, 4, 8, 16), (529, 780, 909, 990), (508, 758, 883, 946),
            (7, 14, 27, 56), (332, 1327, 5242, 19949)):
        e0 = N - N//d - 1
        a = Q(384,N) + Q(18,2560)*(Q(1,d)+Q(3,N))**2
        base = Q(d-1,d) + Q(4096,N**3) + 4*d*d*a*Q(e0-1,e0-2) + Q(2*d*d,(d-1)*N)
        assert 1000*base < uniform
        k = n//d
        e = n-k-1
        c = (j-1) + Q(6*T,5)*Q(k+3,n)**2
        nonmajority = Q(4*n*(e-1),(e-2)*(k+2)*(k+3))*c
        short = Q(2*n,(n-k)*(k+2))
        # The coarse worst-case cap cannot certify the desired gap at low rate.
        old = Q(e,n) + Q(4096,n**3) + nonmajority*T/c + short
        assert (old >= 1) == (d >= 8)
        ratio = Q(e,n) + Q(4096,n**3) + nonmajority + short
        assert 1000*ratio < sharper
        m = comb(e-1, 2) - (e-1)//2
        two = Q(n*e*(e-1),(k+2)*(k+3)*m*(k+1))*c
        assert two*10**12 < cap
        assert 100*T > improvement*c
        # Even the improved sufficient budget exceeds the entire 256-bit range.
        # Symmetry and unimodality give C(n,k+1) >= C(n,256) for all four rates.
        assert comb(n,256) * two > n*(2**128+1)
        print(f'1/{d}: uniform {float(base):.9f}, production {float(ratio):.9f}, '
              f'old {float(old):.9f}, U/P {float(two):.8g}, saving {float(T/c):.4f}')


if __name__ == '__main__':
    verify()
    sampling_control()
