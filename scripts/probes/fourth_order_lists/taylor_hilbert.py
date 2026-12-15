"""Weighted evaluation bounds for the third-order Taylor blocks.

Run python3 scripts/probes/fourth_order_lists/taylor_hilbert.py.
See docs/research/proximity-gap/taylor-hilbert-lists.md.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter
from math import comb

import numpy as np

from adapted_taylor import PROFILES, blocks, small_rank
from capcore import budget_of, capBelow3, capSource, n, tiered


# Agreement, summed rank bound and surplus. The support data is in PROFILES.
RESULTS = {
    "bls": [(728797061, 28575509, 15580306), (482404788, 47614816, 253799321),
            (319567176, 69881927, 437924831), (212807565, 98733800, 162325509852502)],
    "255": [(728750990, 30902117, 93624055), (482382363, 53833548, 16677024122088),
            (319497470, 76643914, 82280811), (212641992, 102477328, 946241336)],
}


def points(t, W, c, M):
    return [(x, q, z) for x in range(min(t, W)+1) for q in range(x+1)
            for z in range(min(c, q)+1) if M <= x+q+z <= W]


def evaluation_rank(pts, y, prime=65537):
    """Small independent check by Gaussian elimination of evaluation columns."""
    pivots = {}
    for r in range((y+2)//3):
        for j in range((y-3*r+1)//2):
            for i in range(y-3*r-2*j):
                col = [x**i * q**j * z**r % prime for x, q, z in pts]
                for p in range(len(pts)):
                    v = col[p]
                    if v:
                        if p not in pivots:
                            inv = pow(v, -1, prime)
                            pivots[p] = [a*inv % prime for a in col]
                            break
                        col = [(a-v*b) % prime for a, b in zip(col, pivots[p])]
    return len(pivots)


def standard_bound(t, c, W, M, y, j, r, populations):
    """Number of columns needed after a cut into parallel planes.

    For fixed (j,r), length counts allowed i from 0 up to length-1.
    The cumulative histogram gives the number of allowed terms for each i.
    """
    simplex = np.minimum(t - (M+2*j+r+2)//3, t - (M+j+r-c+1)//2)
    length = np.minimum(np.minimum(y-2*j-3*r, t-j-r+1), simplex+1)
    length = np.where((r > W-M) | (j+2*r > W-M+c), 0, np.maximum(0, length))
    hist = np.bincount(length.ravel(), minlength=W+1)
    terms = np.cumsum(hist[::-1])[::-1][1:]
    planes = np.sort(populations)[::-1]
    # At cut a, pay for i<a and for every point outside the first a planes.
    cost = np.cumsum(terms - planes[:-1]) + planes.sum()
    return int(min(terms.sum(), planes.sum(), cost.min()))


def rank_bound(m, W, v, c, *, test=False):
    total = 0
    for t, count, cols, rows in blocks(m, W, v, c):
        bounds = np.minimum(cols, rows)
        # The new bound is needed only where both truncations are active.
        if t >= W+m or t < m-W:
            total += int(bounds.sum())
            continue
        cap = min(c, W//3, t)
        i, j, r = np.ogrid[:W+1, :W//2+1, :cap+1]
        i, j, r = np.nonzero((i+2*j+3*r <= W) & (i+j+r <= t))
        w = i+2*j+3*r
        x = i+j+r
        low = np.r_[0, np.cumsum(np.bincount(w, minlength=W+1))]
        assert count == int(low[-1])
        freq = np.bincount(w*(W+1)+x, minlength=(W+1)**2).reshape(W+1, W+1)
        planes = np.cumsum(freq[::-1], axis=0)[::-1]
        J, R = np.ogrid[:W//2+1, :cap+1]
        for y in range(max(t-m+1, 1), min(W, W+t-m)+1):
            M = m+y-t
            assert 1 <= M <= W
            h = standard_bound(t, cap, W, M, y, J, R, planes[M])
            b = int(low[M]-low[y])+h
            assert b >= 0
            at = y+m-1
            if test:
                pts = points(t, W, c, M)
                assert Counter(a for a, _, _ in pts) == Counter(
                    {idx: int(num) for idx, num in enumerate(planes[M]) if num})
                actual = small_rank(m, W, t, c, y)
                exact = evaluation_rank(pts, y)
                assert exact <= h
                assert actual == capBelow3(t, M, c)-capBelow3(t, y, c)+exact
                assert actual <= min(b, bounds[at])
            bounds[at] = min(b, bounds[at])
        total += int(bounds.sum())
    return total


def verify():
    assert comb(311+3, 3)*220 < 2**63
    for m, W, v, c in [(10, 6, 10, 2), (13, 12, 20, 3), (12, 10, 11, 2),
                       (10, 10, 13, 2), (9, 7, 10, 0), (8, 6, 9, 1)]:
        bound = rank_bound(m, W, v, c, test=True)
        print("small", m, W, v, c, "rank bound", bound)
    assert rank_bound(10, 6, 10, 2) == 775
    for budget, profiles in PROFILES.items():
        for (den, m, W, v, c, old_A, old_rank), (A, expected, surplus) in zip(
                profiles, RESULTS[budget], strict=True):
            k = n//den
            assert k <= A < old_A and (k-1)*v < m*A and W <= 118 and v <= 311
            rank = rank_bound(m, W, v, c)
            assert rank == expected < old_rank
            N = capSource(k-1, m*A, W, v, c, Cc=capBelow3)
            B = budget_of(budget)
            assert N-n*rank == surplus > 0 and tiered(A, k, k, v, c) <= B
            assert (capSource(k-1, m*(A-1), W, v, c) <= n*rank or
                    (k-1)*v >= m*(A-1) or tiered(A-1, k, k, v, c) > B)
            print(budget, "1/"+str(den), "rank", rank, "safe", n-A,
                  "surplus", surplus, "gain", old_A-A)


if __name__ == "__main__":
    verify()
