"""Test whether the weighted regular charge can reach order four or higher.

The rank part excludes exactly the block minimum certificate with a cap on
the fourth exponent. It does not assume that this rank estimate is tight.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from math import prod

import numpy as np

from capcore import dsip, n
from weighted_separant import PROFILES


def upper_degree(k, A, W):
    def too_costly(v):
        ratios = [min(Fraction(2*v-2), Fraction(2*W-7, i)) for i in range(1, 5)]
        return v*k**4*prod(ratios)*dsip(A, k, 4) > 2**128

    lo, hi = 1, 2
    while not too_costly(hi):
        hi *= 2
    while hi > lo+1:
        mid = (lo+hi)//2
        if too_costly(mid):
            hi = mid
        else:
            lo = mid
    return lo


def counts(tmax, width, cap):
    """All fourth-order capped counts below each weight through width."""
    ts = np.arange(tmax+1)[:, None]
    row = np.minimum(ts+1, np.arange(width+1)[None, :])
    for d in range(2, 5):
        for t in range(1, tmax+1):
            row[t, d:] += row[t-1, :-d]
    cut = row.copy()
    shift = 4*(cap+1)
    if shift <= width and cap < tmax:
        cut[cap+1:, shift:] -= row[:-cap-1, :-shift]
    return cut


def exclude(den, A):
    k, D = n//den, n//den-1
    assert 2*k**5*dsip(A, k, 5) > 120*2**128
    assert A*6 < n*5 and A**2 < n*D
    checked = 0
    W = 4
    while True:
        vmax = upper_degree(k, A, W)
        vmin = max(2, (W+3)//4)
        if vmin > vmax:
            break
        mmax = ((4*W+2)*n*D-1)//(n*D-A*A)
        vmax = min(vmax, (mmax*A-1)//D)
        if vmax >= vmin:
            ts = np.arange(vmax+1)[:, None]
            for c in range(1, W//4+1):
                pre = counts(vmax, W+mmax, c)
                heights = pre[:, W+1]
                # Upper bound every cumulative source or scaled charge summed in int64.
                assert int(heights.max())*(vmax+1)*(mmax+W)*n < 2**63
                for m in range(1, mmax+1):
                    tmax = min(vmax, (m*A-1)//D)
                    if tmax < vmin:
                        continue
                    t = ts[:tmax+1]
                    y = np.arange(1-m, W+1)[None, :]
                    rows = pre[t, np.maximum(y+m-t, 0)] - pre[t, np.maximum(y-t, 0)]
                    cols = heights[t] - pre[t, np.maximum(y, 0)]
                    R = np.minimum(rows, cols).sum(axis=1)
                    surplus = np.cumsum(heights[:tmax+1]*(m*A-D*t[:, 0])-n*R)
                    assert int(surplus[vmin:].max()) <= 0, (den, W, c, m)
                    checked += tmax-vmin+1
        W += 1
    print("1/"+str(den), "last W", W-1, "profiles excluded", checked)


if __name__ == "__main__":
    for rate, agreement, *_ in PROFILES["bls"]:
        exclude(rate, agreement)
