"""Exact degree layers and simultaneous height in critical-product.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: critical_product.py")


from functools import cache
from types import SimpleNamespace

if __package__:
    from . import hermite_layers as hl
else:
    import hermite_layers as hl

A = 722000000
D, W, V, C, H = hl.D, hl.W, hl.V, hl.C, hl.H
GAMMA, L = A - D + 4, hl.M * A
SURPLUS = L * hl.Z - hl.COST
HEIGHT = 35486562831


@cache
def clipped(i, degree):
    """One quotient support with universal reductions and a total-degree cut."""
    b, y1, y2, y3, y4, _ = (hl.LinearForm(e + (0,)) for e in hl.I)
    x = y1 + y2 + y3 + y4
    t = x + b
    box = [(0, V), (0, W), (0, W), (0, W), (0, C - i), (0, 0)]
    return hl.count(
        box,
        [
            t - min(V - i, degree),
            y1 + 2 * y2 + 3 * y3 + 4 * y4 + 4 * i - W,
            3 * t + 2 * x + 5 * i - H,
        ],
    )


def mass(height):
    """Within each layer the total-degree ceiling can drop at most once."""
    assert 0 < GAMMA < D and C * GAMMA <= L
    total = 0
    for i in range(1, C + 1):
        start = L + W + GAMMA - 1 - i * (height + 4 + GAMMA)
        if start < 0:
            break
        degree, rem = divmod(start, D)
        first = min(GAMMA, rem + 1)
        total += first * clipped(i, degree)
        if first < GAMMA and degree > 0:
            total += (GAMMA - first) * clipped(i, degree - 1)
    return total


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert (hl.N, D, hl.M, W, V, C, H) == (
        2**30,
        2**29 - 1,
        2480,
        1843,
        3317,
        401,
        11681,
    )
    z, degree, weight = hl.dimensions(SimpleNamespace(W=W, v=V, c=C), hl.TILT)
    rank = hl.rank(hl.M, W, V, C, hl.TILT)[2]
    assert z == hl.Z and D * degree - weight + hl.N * rank == hl.COST
    assert (L, GAMMA, SURPLUS) == (1790560000000, 185129093, 166489840945840043469739)
    assert SURPLUS // GAMMA == 899317542412634
    print("cost, surplus, gamma", hl.COST, SURPLUS, GAMMA)

    for d, w, q, expected in [
        (1, 4, 1, 34722859),
        (2, 6, 1, 52748079),
        (12, 8, 2, 81972344),
        (15, 8, 1, 86497762),
        (16, 8, 1, 88149603),
        (10, 9, 1, 87438623),
        (7, 10, 1, 92183887),
        (3, 12, 3, 105278320),
        (4, 16, 4, 141119605),
        (5, 20, 5, 177342576),
    ]:
        grade = max(3 * d, 5 * ((w + 3) // 4))
        shifted = hl.shifted(1, d, w, q, grade)[2]
        lower = -(-SURPLUS // shifted)
        assert lower == expected and lower > 4
        print("degrees, shifted sum, excess", (d, w, q), shifted, lower)

    for shifts, expected in [
        ((6, 21, 0, 30), 889793763752743),
        ((65, 4, 1, 195), 887956562364376),
    ]:
        total = hl.shifted(1, *shifts)[2]
        assert total == expected and GAMMA * total < SURPLUS
        print("excluded shifts", shifts, total)
    assert 20 // 4 == 5

    top = (L + W + GAMMA - 1) // D
    for slope, expected in [(66, 905054219443645), (67, 892444333116789)]:
        total = sum(
            clipped(i, top - i * slope) for i in range(1, min(C, top // slope) + 1)
        )
        assert total == expected and (GAMMA * total < SURPLUS) == (slope == 67)
        print("coarse slope and sum", slope, total)
    assert HEIGHT < 67 * D - GAMMA - 5 == 35785221939
    above, below = mass(HEIGHT), mass(HEIGHT + 1)
    assert above == 166489840949321767103781
    assert below == 166489840945081271415105
    assert above >= SURPLUS > below
    print("height cap and adjacent mass bounds", HEIGHT, above, below)


if __name__ == "__main__":
    verify()
