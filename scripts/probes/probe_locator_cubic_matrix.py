#!/usr/bin/env python3
"""Direct cubic specialization test for #4780. Requires python-flint.

Each worker materializes a 7,924 by 6,435 modular matrix and a rank scratch
copy. Start with --jobs 1. The support oracle independently predicts which
specializations must gain rank when the four nonjoint checks are appended.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement
from math import prod

from flint import nmod_mat
from probe_locator_annihilator import cubic, direct, grid

P = 65537
N, K, A = 16, 4, 8
M = N - A + 1


def specialize(case):
    u, v, scalar, expected = case
    x = grid(N, P)
    y = [(a + scalar * b) % P for a, b in zip(u, v)]
    locator = [[pow(t, j, P) for j in range(M)] for t in x]
    coeffs = [[(a * b) % P for a in c[:K] for b in c] for c in locator]
    # Index columns by free-message monomial and a locator functional.
    monomials = [
        h for d in range(M + 1) for h in combinations_with_replacement(range(K), d)
    ]
    offsets = {h: M * i for i, h in enumerate(monomials)}
    rows = [h for h in monomials if len(h) < M]
    nr, nc = len(rows) * N, len(offsets) * M
    assert (nr, nc) == (7920, 6435)
    # The last four rows start at zero. Every other row is a monomial
    # times (f_t(x) - y(x)) tensored with the site evaluation on V.
    mat = nmod_mat(nr + A - K, nc, P)
    for idx, h in enumerate(rows):
        left = [offsets[tuple(sorted((*h, i)))] + j for i in range(K) for j in range(M)]
        for site in range(N):
            row = idx * N + site
            for col, c in zip(left, coeffs[site]):
                mat[row, col] = c
            for j, b in enumerate(locator[site]):
                mat[row, offsets[h] + j] = -y[site] * b % P
    rank = mat.rank()
    den = [pow(prod(t - s for s in x if t != s), -1, P) for t in x]
    for i in range(A - K):
        for j in range(M):
            mat[nr + i, j] = (
                sum(c * b * pow(t, i + j, P) for t, c, b in zip(x, den, v)) % P
            )
    gain = mat.rank() - rank
    assert 0 <= gain <= A - K and (gain > 0) == expected, (scalar, rank, gain, expected)
    print("scalar, nullity, rank gain", scalar, nc - rank, gain, flush=True)
    return nc - rank, gain


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("use assertions and a positive job count")
    x = grid(N, P)
    u, v = cubic(x, P)
    truth, _ = direct(x, u, v, K, A, P)
    assert len(truth) == 29
    outside = next(i for i in range(P) if i not in truth)
    cases = [(u, v, t, t in truth) for t in [outside, *sorted(truth)]]
    # A positive-dimensional family of joint witnesses, and one extra bad label.
    w = [0] * (N // 2) + [1] * (N // 2)
    cases.extend([([0] * N, w, t, t == 0) for t in (0, 1)])
    if args.jobs == 1:
        results = list(map(specialize, cases))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(specialize, cases))
    assert results == [(0, 0)] + [(1, 1)] * 29 + [(495, 4), (2, 0)]
    print("cubic", sorted(Counter(results[:-2]).items()))
    print("persistent", results[-2:])


if __name__ == "__main__":
    main()
