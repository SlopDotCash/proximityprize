#!/usr/bin/env python3
"""Arithmetic for the interval-capped signed comparison in mca-interval-minor.md.

The local variables are i,j,l,s,g,c. Globally g counts the positive
width over a jet monomial. Both calculations retain the extra j+2l cap.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache

import probe_mca_eighth_minor as old
from probe_mca_signed_minor import ac, c, n

if not __debug__:
    raise RuntimeError("requires assertions")
k = n // 8
D = k - 1


@cache
def rankj(m, W, L, H, U):
    """Exact enlarged local rank, omitting only the t cap."""
    if m <= 0:
        return 0
    bounds = [(0, W), (0, W), (0, L), (0, m - 1), (1, m), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 1), H),
        ((0, 0, 0, 1, 1, 0), m),
        ((0, 1, 2, 0, 0, 0), U),
    ]
    sub = [
        ((0, 0, 0, -3, 1, 0), 0),
        ((0, 0, 1, -2, 1, 0), L),
        ((3, 6, 9, 0, 1, 0), 3 * W),
        ((2, 4, 7, 0, 1, 0), 2 * W + L),
        ((0, 1, 3, 0, 1, 0), W),
        ((0, 2, 4, 0, 1, 0), W + L),
        ((3, 12, 18, 0, 4, 0), 6 * W),
        ((2, 8, 13, 0, 3, 0), 4 * W + L),
    ]
    # g <= s+B, g <= e+B, 2g <= 2e+i+B, for each affine choice of B.
    for j, l, b in ((0, 2, U), (2, 4, 2 * U), (1, 3, U + L)):
        sub.extend(
            [
                ((0, j, l, -1, 1, 0), b),
                ((1, j + 2, l + 3, 0, 1, 0), W + b),
                ((1, j + 4, l + 6, 0, 2, 0), 2 * W + b),
            ]
        )
    return c.brion(bounds, base, sub)


@cache
def source(M, W, L, H, V, U):
    bounds = [(0, W), (0, W), (0, L), (0, V), (1, M), (0, H)]
    base = [
        ((1, 2, 3, 0, 0, 0), W),
        ((1, 1, 1, 1, 0, 1), H),
        ((2, 2, 2, 2, 1, 0), M),
        ((0, 1, 2, 0, 0, 0), U),
        ((1, 1, 1, 1, 0, 0), V),
    ]
    return c.brion(bounds, base, [])


@cache
def popz(W, L, V, H, U):
    """Successive widths give population, then twice the degree sum."""
    assert H >= V >= W >= 3 * L >= 0 and U >= 0
    X = source(2 * V + 1, W, L, H, V, U)
    N = source(2 * V + 2, W, L, H, V, U) - X
    J, r = divmod((2 * V + 1) * N - X, 2)
    assert r == 0
    return N, J


A = 322235000
rows = old.rows.copy()
pr = old.pr.copy()
early, middle, peel = old.early, old.middle, old.peel
pr[0] = ((67, 64, 3570, 16), [])
pr[1] = ((121, 119, 5000, 29), early[1])
pr[2] = ((1200, 1200, 42750, 300), middle[1])
pr[3] = ((2200, 2112, 231000, 528), peel[1])
pr[4] = (pr[4][0], [*pr[4][1][:2], (2, 2, 6, F(53, 4)), (2, 2, 6, 13, 2), (2, 2, 5, 18)])
end = 53 * D // 4
for key in ("E1", "E2d", "E3"):
    row = rows[key]
    rows[key] = (*row[:7], end, *row[8:])
row = rows["E3"]
rows["E3x"] = (*row[:4], 13, 13, 13 * D, end, *row[8:12], 90000000000, 39000, 5)


def testj(name, row, z):
    w, a, x, y, u, v, lo, hi, m, W, L, V, H, i, b = row
    U = W // 2
    if z == 2:
        if name in ("E1", "E6"):
            U = W * 59 // 100
        if name == "E2d":
            U, i = 528598, 40236
        if name == "E3":
            U, i = 516136, 40281
        if name == "E3x":
            U = W * 55 // 100
    assert w == 6 and a == 1 and z in (2, 3) and (b != 4 or i % 3 == 0)
    assert i > 0 and max(H, (m + i * b) * A) < ac.P
    assert H - y >= max(V, m + i * b + W)
    fee = c.mixed(k, A, (y, max(v, w + 3), w), (H, V, W), True)
    N, J = popz(W, L, V, H, U)
    vv = []
    for h in (x, y):
        costs = []
        for g in range((m + i - 1) // i + b + 1):
            q = m + i * (b - g)
            costs.append(rankj(q, W, L, H, U) - rankj(q - g, W - w, L - a, H - h, U - z))
        assert costs[-1] == 0
        for d in range(u, v + 1):
            P, K = popz(W - w, L - a, V - d, H - h, U - z)
            dim = N - P
            for t in [max(lo, d * D), hi] + (
                [D + 3 * A] if b == 4 and max(lo, d * D) <= D + 3 * A <= hi else []
            ):
                eta = min(A - D, F(t - 4 * D, 3)) if b == 4 else A - D
                M = (m + b * i) * A - i * (t + eta)
                assert dim > 0 and M > 0 and t <= hi
                val = dim * M + P * t - D * (J - K) - n * max(costs)
                vv.append((F(val, m * dim), h, d, t, costs.index(max(costs))))
    r, *args = min(vv)
    print(name, z, "cap", U, "slope", i, "floor", r // 1, args, fee, flush=True)
    return r, fee


def main():
    sig = []
    assert old.Q == 1447277727 and end == 1778384882
    for name, row in rows.items():
        if row[:2] == (6, 1):
            # Both possible actual maxima of j + 2l are required.
            sig.append(min(testj(name, row, z) for z in (2, 3)))
        else:
            sig.append(old.test(name, row, A))
    old.finish(A, rows, pr, sig, (3570, 160, 64), 229)


if __name__ == "__main__":
    main()
