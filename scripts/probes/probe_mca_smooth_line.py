"""Exact arithmetic for the smooth-grid line family. No field search needed."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")

from math import comb, isqrt

assert 17**64 > 2 * 2**256
assert (16 * isqrt(64)) ** 64 < (2**250) ** 2
assert 2**257 >= 2 * 2**256
assert 277 - 15 >= 257
assert all(277 % a for a in range(2, isqrt(277) + 1))
assert 2 * (277**2 - 1) < 2**18
mask = 64 * 16 * 256
assert mask == 2**18
n = 2**30
for s in [1, 2, 4, 8, 16, 32]:
    N = n // s
    assert N // 128 >= 2**18
    for rate in [2, 4, 8, 16]:
        K = N // rate
        k = s * K
        L = (N - K - 2) // 2
        assert K >= 6 and K % 2 == 0 and 2 * L == N - K - 2
        assert K >= mask and 2 * L >= 2 * mask
        assert 2 * L - mask + 3 >= mask - 1
        assert 2 * L - 1 >= 3
        assert min(K // 2 + 1, L) >= 256
        assert N // 2 >= 512
        assert comb(512, 256) > 2**128 + n
        assert n <= (2**250) // 2**128
        assert n // rate == k
        print("s", s, "rate 1/", rate, "N", N, "K", K, "hits", k + 2 * s)
