"""Exact Taylor numerator gradings and paired base volumes for sixteen-base.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: sixteen_base.py")


from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil

if __package__:
    from . import graded_volume as gv
else:
    import graded_volume as gv

K = 2**29


def add(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def mul(n, row):
    return tuple(n * x for x in row)


def le(a, b):
    return all(x <= y for x, y in zip(a, b, strict=True))


def mixed(family):
    """Polarize after checking exact vertex decomposition of each sum."""
    normals = tuple(tuple(-int(i == j) for j in range(5)) for i in range(5)) + (
        (1,) * 5,
        (0, 1, 2, 3, 4),
    )
    if len(family[0]) == 3:
        normals += ((0, 0, 1, 2, 3),)
    rows = [(0,) * 5 + mul(gv.SCALE, caps) for caps in family]
    assert all(max(n) <= a for r in rows for n, a in zip(normals, r, strict=True))
    solvers = list(gv.bases(normals))

    @cache
    def volume(sub):
        return gv.volume(normals, solvers, sub)

    return sum(
        (-1) ** (5 - i) * volume(sub)
        for i in range(1, 6)
        for sub in combinations(rows, i)
    )


def test(d, w):
    # Only weight eight uses the third cap.
    def vec(x, y, z):
        return (x, y, z) if w == 8 else (x, y)

    charge = 3 if w <= 9 else 4
    h = vec(d, w, 5)
    rise = vec(0, 1, 1)
    last = vec(1, 4, 3)
    s = add(h, mul(-1, last))
    level = add(s, rise)
    b = add(h, rise)
    u = add(level, mul(-1, last))
    pair = add(b, u)
    assert le(last, level) and pair == mul(2, level) and le(s, level)
    for i, j, a, r in product(
        range(w + 1), range(w // 2 + 1), range(w // 3 + 1), range(2)
    ):
        weight = i + 2 * j + 3 * a + 4 * r
        if weight <= w and i + j + a + r <= d:
            assert le(vec(d, weight, weight - i - j - a - r), h)
            if r:
                assert a <= charge - 2
    for i in range(4):
        assert le(vec(0, 1, int(i > 0)), rise)
    # Replacement of a symbol by a word times the raising operator applied
    # to a frozen coefficient. No coefficient means the scalar one.
    caps = {"S": s, "R": level, "C": level, "B": b, "U": u}
    wt = {"S": (3, charge), "R": (1, 1), "C": (1, 1), "B": (2, 0), "U": (0, 2)}
    for name, out, raising, degree in [
        ("S", "SR", None, 0),
        ("R", "S", "R", charge - 2),
        ("R", "BU", None, 0),
        ("C", "S", "C", charge - 2),
        ("C", "BU", None, 0),
        ("B", "S", "B", charge - 1),
        ("B", "BC", None, 0),
        ("U", "S", "U", charge - 3),
    ]:
        coeff = add(caps[raising], rise) if raising else mul(0, level)
        assert le(add(coeff, *(caps[x] for x in out)), add(caps[name], level))
        assert le(add(wt[name], (1, 1)), add((0, -degree), *(wt[x] for x in out)))
    assert le((1, 1), add(wt["S"], (0, -1))) and le((1, 1), add(wt["B"], (0, 1)))
    assert le((1, 1), wt["R"]) and add(b, mul(-1, last)) == level
    v = mixed((h, level, level, level, level))
    m = mixed((h, s, level, level, pair))
    assert m == 2 * mixed((h, s, level, level, level))
    leading = v - m / (2 * charge)
    exact = v * K**4 - m * (K - 5) ** 4 / (2 * charge)
    print(
        (d, w),
        "ambient",
        v,
        "paired",
        m,
        "leading",
        leading,
        "ceiling",
        ceil(exact),
        flush=True,
    )
    return v, m, leading, ceil(exact)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert gv.SCALE == 36
    for d, w, bound in (
        (16, 8, F(41425, 24)),
        (17, 8, F(14885, 8)),
        (30, 7, F(15320, 9)),
        (10, 9, F(6897, 4)),
        (7, 10, F(454325, 288)),
        (6, 11, F(51505, 36)),
    ):
        v, m, leading, cost = test(d, w)
        assert leading == bound
        if (d, w) == (16, 8):
            assert (v, m) == (F(19143, 8), 4001)
            assert m * 36**5 == 241925170176
            assert cost == 143393933640286001336343377998452291923
        if (d, w) == (17, 8):
            assert (v, m) == (F(20631, 8), F(8619, 2))
            assert 6 * (v - 1750) - m == F(2655, 4)
            assert cost > 1750 * K**4
            # If R,C omit slots 3 and 4, S has weight two and the
            # auxiliary base equation uses one level with weight one.
            assert v - m / 4 == F(3003, 2)
            special = ceil(v * K**4 - (m / 4) * (K - 5) ** 4)
            assert special < 1750 * K**4
            print("restricted degree seventeen", special)
        else:
            assert cost < 1750 * K**4


if __name__ == "__main__":
    verify()
