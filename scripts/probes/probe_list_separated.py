"""Exact two-level interpolation and four-set deletion at 722 million hits."""

from fractions import Fraction
from math import comb

from probe_list_root_cover import cost


def check():
    n = 2**30
    D, A, e = n // 2 - 1, 722_000_000, 3_787_500
    r, t, b, v = 695, 448, 811, 163
    hits_outside = (n // 2 + e) // 2
    cutoff = r * A - (r - t) * hits_outside
    rank = n // 2 * (cost(r, v) + cost(t, v))

    # Always count a column with nonnegative multiplicity. The second
    # calculation charges even negative multiplicities, and drops row h.
    source = sum(
        max(0, cutoff - D * j - (D - 1) * h)
        for h in range(v + 1)
        for j in range(b - h + 1)
    )
    pairs = comb(b + 2, 2) - comb(b - v + 1, 2)
    total_degree = sum(j * min(j + 1, v + 1) for j in range(b + 1))
    lower = pairs * cutoff - D * total_degree
    population = (
        2 * b * v - v**2 + b + D * (4 * b * v - 2 * b - 2 * v**2)
        + Fraction(v * (n - D), A - D)
    )
    B = 254_483_254_504_032
    if not (cutoff == 435_018_686_118 and max(cutoff + 1, 2 * b**3 + 2) < 2**254):
        raise ArithmeticError("degree or characteristic")
    if (cost(r, v), cost(t, v)) != (31_832_564, 11_963_390):
        raise ArithmeticError("local ranks")
    if not (lower - rank == 1_634_088_128 and source - rank == 64_557_594_352):
        raise ArithmeticError("column surplus")
    if not (n // 2 + 2 * e < 3 * A - n - D and B <= population < B + 1):
        raise ArithmeticError("partner or population bound")
    L = 154095187621958656428822154526901524485
    # Direct deletion with the original ordered count.
    m, remove = 220 * 10**18, 51 * 10**18
    if not (m**4 * (2 * B) <= L**2 * remove and 2**67 < m - remove <= m <= L):
        raise ArithmeticError("deletion")
    # At least four orderings witness each forbidden four-set.
    m, edges = 519202450546949271063, 389401837910211953297
    if not (0 < m <= L and 2 * L**2 * (edges - 1) < B * m**4 <= 2 * L**2 * edges):
        raise ArithmeticError("four orderings and thinning")
    retained = (9 * (3 * m - edges) + 34) // 35
    if not (2**68 < retained == 300395703530734935401):
        raise ArithmeticError("two integer degree thresholds")
    print("cutoff", cutoff, "surplus", source - rank, "lower surplus", lower - rank)
    print("endpoint cap", B, "retained", retained, "directed difference at least", e + 1)


if __name__ == "__main__":
    check()
