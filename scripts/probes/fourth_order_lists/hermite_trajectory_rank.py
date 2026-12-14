"""Exact primary comparisons for hermite-trajectory-rank.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_trajectory_rank.py")


from fractions import Fraction as F
from math import ceil
from types import SimpleNamespace

if __package__:
    from .triangular_count import rank
    from .triangular_profiles import dimensions
else:
    from triangular_count import rank
    from triangular_profiles import dimensions

N = 2**30
S = 4
FACTOR = F(S + 1, S + 2)
# Reciprocal rate, fixed A, comparison multiplicity, (m,W,v,c,tilts),
# expected minimum agreements, maximum multiplicities, small equations.
ROWS = (
    (
        2,
        723197989,
        33,
        (2480, 1843, 3317, 401, ((3, 2, 11681),)),
        (723081787, 722676981, 34, 41, 1024408964),
    ),
    (
        4,
        474144200,
        29,
        (2360, 2310, 4143, 425, ((1, 4, 11422),)),
        (474097092, 473686355, 29, 35, 5851381308),
    ),
    (
        8,
        310672580,
        26,
        (2420, 2905, 5568, 460, ()),
        (310672003, 310365553, 26, 31, 984977683),
    ),
    (
        16,
        204297571,
        15,
        (1962, 2813, 5943, 414, ()),
        (204272288, 204108189, 15, 18, 33538022267),
    ),
)


# Projection cutoff and cofactor bounds at fixed and minimum agreements.
COFACTORS = {
    2: (1787284083594, 34, 27),
    4: (1113110609726, 29, 24),
    8: (747414889598, 26, 21),
    16: (398861940503, 15, 12),
}


# Total degree budget, six times the weighted cutoff, guaranteed dimension.
WEIGHTED = {
    2: (90834015852885212596530261, 10723920660320, 1024410860),
    4: (175602322252747423756581875, 6678911385010, 5851389339),
    8: (397980046850288704960276676, 4484497633350, 985013304),
    16: (202218363818977021340087957, 2393329965462, 33538058277),
}


def primary(q, A, ell, support, expected):
    m, W, v, c, tilts = support
    D = N // q - 1
    assert S <= D < A <= N and W >= S * c > 0
    assert all(a >= 0 and b > 0 and a * v <= limit for a, b, limit in tilts)
    Z, P, U = dimensions(SimpleNamespace(W=W, v=v, c=c), tilts)
    R = rank(m, W, v, c, tilts)[2]
    cost = D * P - U + N * R
    assert Z > 1 and D * P >= U and 0 < R <= m * Z
    projection = 1 + cost // (Z - 1)
    assert D * v < projection and projection + S < (Z + 1) * D * v < 2**100

    def cutoff(a, h, factor):
        return m * a - factor * h * (a - D + S)

    def first(factor):
        h = ell - 1
        assert factor * h < m
        a = (cost - (Z - 1) * factor * h * (D - S)) // ((Z - 1) * (m - factor * h)) + 1
        assert D < a <= N
        assert (
            (Z - 1) * cutoff(a - 1, h, factor) <= cost < (Z - 1) * cutoff(a, h, factor)
        )
        return a

    def maximum(factor):
        # The comparison decreases strictly in h = multiplicity - 1.
        step = (Z - 1) * factor * (A - D + S)
        h = ceil(F(m * A * (Z - 1) - cost, step)) - 1
        assert 0 <= h < v
        assert (
            (Z - 1) * cutoff(A, h + 1, factor) <= cost < (Z - 1) * cutoff(A, h, factor)
        )
        return h + 1

    old, new = first(1), first(FACTOR)
    before, after = maximum(1), maximum(FACTOR)
    L = cutoff(A, after - 1, FACTOR)
    count = Z - cost // L
    assert count >= 2 and projection <= L < 2**50
    assert (old, new, before, after, count) == expected

    g = A - D
    assert g >= 10
    multiplier = 5 * (g + 2)
    assert sum(max(0, 6 * (g + i) - multiplier) for i in range(5)) == multiplier
    improved = 6 * m * A - multiplier * (after - 1)
    threshold = Z - 6 * cost // improved
    assert threshold > count and (cost, improved, threshold) == WEIGHTED[q]
    print(
        "weighted budget, scaled cutoff, independent equations",
        cost,
        improved,
        threshold,
    )

    def cofactor(a):
        gamma = a - D + S
        margin = m * a - projection - S * v
        j = margin // gamma
        assert 0 <= j < v and j * gamma <= margin < (j + 1) * gamma
        return j + 1

    assert (projection, cofactor(A), cofactor(new)) == COFACTORS[q]
    print("cofactor multiplicities", cofactor(A), cofactor(new))
    print("rate denominator, Z, R, projection cutoff", q, Z, R, projection)
    print("minimum agreements and gain", old, new, old - new)
    print("multiplicities, cutoff, independent equations", before, after, L, count)
    print("common factor caps", v // after, W // after, c // after)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    for row in ROWS:
        primary(*row)
