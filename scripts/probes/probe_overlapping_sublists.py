"""Exact checks for overlapping-sublists.md."""

import argparse as _argparse

if __name__ == "__main__":
    _argparse.ArgumentParser(
        allow_abbrev=False,
        description="Exact checks for overlapping-sublists.md.",
        epilog="Run without arguments.",
    ).parse_args()

from math import comb

if __package__:
    from .shared_locator_rank import BLS
else:
    from shared_locator_rank import BLS

N, D, A = 2**30, 2**29 - 1, 549453955
B = BLS // 2**128
CUTOFFS = (547314799, 566597577, 599391568, 652706105, 729858042, 820595691)


def bound(total, r, hits):
    """Floor of the binomial bound divided by the overlap correction."""
    assert 0 < r < total and D < hits < N
    s = total - r
    g = hits - D
    # The smaller normalized site count is h/w.
    if hits * s <= (N - hits) * r:
        h, w = hits, r * g
    else:
        h, w = N - hits, s * g
    j = (w + h - 1) // h
    assert (j - 1) * h < w <= j * h
    denominator = j * w - comb(j, 2) * h
    assert denominator >= w
    return comb(total, r) * w // denominator


def worst(total, hits):
    return max((bound(total, r, hits), r) for r in range(1, total))


def base_cases():
    """Check the identity at the maximizing line for small rank caps."""
    for s in range(1, 150):
        for size in range(2, s + 2):
            j = (s + size - 2) // (size - 1)
            gap = s * (s + 1) - size * (j * s - comb(j, 2) * (size - 1))
            assert (
                4 * gap
                == (2 * s + 1 - j * size) ** 2 + j * size * (j - 2) * (size - 2) - 1
                >= 0
            )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert B == 154095187621958656428822154526901524485
    assert comb(130, 65) < B < comb(131, 65)
    base_cases()
    g = A - D
    assert (g, N - A) == (12583044, 524287869)
    value, r = worst(131, A)
    assert (value, r) == (138850211478582867608153377547265364492, 66)
    assert value == comb(131, 66) * 817897860 // 1111507851 < B
    print("budget, sum 131 maximum, maximizing message dimension", B, value, r)
    # Independent split test using only the first two lines at the target.
    for r in range(1, 131):
        s = 131 - r
        c = comb(131, r)
        assert (
            c <= B
            or (2 * r * g - A) * (B + 1) > c * r * g
            or (2 * s * g - (N - A)) * (B + 1) > c * s * g
        )
    surviving = [r for r in range(1, 132) if bound(132, r, A) > B]
    assert surviving == list(range(60, 73))
    print("sum 132 surviving message dimensions", surviving)
    for total, hits in enumerate(CUTOFFS, 131):
        # Both arguments of the minimum decrease with the number of hits.
        before = worst(total, hits - 1)[0]
        after = worst(total, hits)[0]
        assert before > B >= after
        print(
            "sum, first certified hits, maxima before and at cutoff",
            total,
            hits,
            before,
            after,
        )


if __name__ == "__main__":
    verify()
