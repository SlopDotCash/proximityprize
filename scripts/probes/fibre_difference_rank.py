"""Fibre ranks and exact restricted list bounds in fibre-difference-rank.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from fractions import Fraction
from math import comb, prod

if __package__:
    from .kernel_slicing import BLS, A, N
else:
    from kernel_slicing import BLS, A, N

BUDGET = BLS >> 128
FAILURES = {2: 524287967, 4: 794820609, 8: 931135489, 16: 1002438657}


def incidence(k, h, hits, rank, dim):
    assert 1 <= rank <= dim <= k <= hits <= N
    shifts = (h * (j // rank) for j in range(dim))
    return int(prod(Fraction(N - k + 1 + t, hits - k + 1 + t) for t in shifts))


def profile(rate_den, fibres, q, bound, hits):
    """At least q fibres of rank at most bound. Others unrestricted."""
    assert N % fibres == fibres % rate_den == 0
    d, h = fibres // rate_den, N // fibres
    assert d <= q <= fibres and 0 < bound <= h
    rows = []
    for rank in range(1, min(h, q * bound // (q - d + 1)) + 1):
        dim = d * rank - q * max(0, rank - bound)
        assert rank <= dim <= d * rank
        rows.append((incidence(d * h, h, hits, rank, dim), rank, dim))
    return max(rows)


def rank_one(hits):
    """Sample one representative in each of 128 fibres."""
    h = N // 128
    gamma = Fraction(hits - N // 2 + 1, h)
    assert 1 <= gamma < 2
    return max((int(comb(128, t) / (1 + t * (gamma - 1))), t) for t in range(1, 65))


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert N == 2**30 and A == N - 524287870 + 1
    cases = (
        (2, 64, 33, 1, 894760385091186704673222244366594, 8, 25),
        (2, 128, 85, 1, 146027113999708403420080665188637295383, 2, 43),
        (4, 128, 34, 1, 51976826649836919177417349726392490425, 4, 26),
        (8, 128, 16, 1, 613038206198156621094177354701413, 16, 16),
        (16, 256, 16, 1, 121165287625610887854378913786434520381, 16, 16),
        (16, 128, 9, 2, 983952594919469606769022305, 4, 14),
    )
    for z, fibres, q, b, limit, rank, dim in cases:
        hits = N - FAILURES[z] + 1
        assert profile(z, fibres, q, b, hits) == (limit, rank, dim)
        assert limit <= BUDGET
        print(z, fibres, q, b, hits, rank, dim, limit, BUDGET // limit)
    upper = profile(2, 128, 85, 1, A)
    assert upper == (146016723499094069932801591671397588091, 2, 43)
    assert upper[0] <= BUDGET < profile(2, 128, 84, 1, A)[0]
    limit, t = rank_one(A)
    assert (limit, t) == (725770155553428100798824961374652798, 64)
    assert BUDGET // limit == 212
    print("BLS half", A, upper, "rank one", limit)


if __name__ == "__main__":
    verify()
