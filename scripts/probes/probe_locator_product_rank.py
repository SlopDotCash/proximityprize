"""Exact contraction bounds for locator-product-rank.md."""

import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Exact contraction bounds for locator-product-rank.md.",
        epilog="Run without arguments.",
    ).parse_args()

from functools import cache
from math import comb

if __package__:
    from .probe_overlapping_sublists import A, B, D, N, bound
else:
    from probe_overlapping_sublists import A, B, D, N, bound

TOTAL = 132
CEILINGS = (133, 139, 193, 202, 203, 203, 203, 203, 202, 201, 194, 139, 133)


@cache
def population(r, s, q):
    """Upper bound when the multiplication kernel has dimension at most q."""
    assert r >= 1 and s >= 0 and 0 <= q <= (r - 1) * s
    if not q:
        return s + 1
    if q == (r - 1) * s:
        return comb(r + s, r)
    low = (q + r - 2) // (r - 1)
    other = q - (q + s - 1) // s
    return max(
        population(r - 1, s, q - c)
        + population(r, c - 1, min(other, (r - 1) * (c - 1)))
        for c in range(low, min(q, s) + 1)
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert B == 154095187621958656428822154526901524485
    assert (A, A - D, N - A) == (549453955, 12583044, 524287869)
    splits = [r for r in range(1, TOTAL) if bound(TOTAL, r, A) > B]
    assert splits == list(range(60, 73))
    assert (N - A) // min(TOTAL - r for r in splits) == 8738131 < A - D
    print("r s minimum_kernel maximum_product population_at_next_product")
    for r, ceiling in zip(splits, CEILINGS, strict=True):
        s = TOTAL - r
        q = r * (s + 1) - ceiling
        safe = population(r, s, q - 1)
        assert safe <= B < population(r, s, q)
        if r == s:
            assert (q, safe) == (4219, 152033800230877348016210866366379885346)
        print(r, s, q, ceiling, safe)


if __name__ == "__main__":
    verify()
