"""Two isolated linear cells of the half-rate proof in graded-cells.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_cells.py")


from fractions import Fraction as F
from itertools import pairwise
from math import ceil, prod

SCALE = 12
# (total, weight): (coefficient of total, hypersurface multiplier, base count)
CASES = {(16, 8): (4, F(84311, 36), F(6335, 2)), (10, 9): (2, F(13627, 6), F(11025, 4))}


def isolated(k, d, w):
    """Use the graded hypersurface and the covered base locus."""
    assert k >= 6
    _, degree, points = CASES[d, w]
    return degree * k**4 - points * (k - 3) ** 4 / 6


def populations(limit):
    """Counts and total positive lengths at each exact weight."""
    z = [1] + [0] * limit
    m = [0] * (limit + 1)
    for i in range(1, 5):
        for j in range(i, limit + 1):
            z[j] += z[j - i]
            m[j] += m[j - i] + z[j - i]
    return z, m


def check(d, w):
    a, degree, points = CASES[d, w]
    E, G = d - 1, w - 3
    assert E - 1 >= G > a > 0 and SCALE % a == 0
    if d == 16:
        assert (
            max(
                a * t + min(w, 4 * x)
                for t in range(d + 1)
                for x in range(t + 1)
                if 3 * t + 2 * x <= 51
            )
            == a * E + w
        )
    rows = ((E, w), (E - 1, w - 4), (E - 1, G), (E, w + 1), (E - 1, G))
    assert sum(u < v for u, v in rows) == int(d == 10)
    assert all(2 * u >= v > 0 and SCALE * v >= 4 for u, v in rows)
    assert all(
        u + 1 <= cost * E and v <= cost * G and a * u + v <= cost * (a * (E - 1) + G)
        for (u, v), cost in zip(rows[1:], (3, 1, 2, 1), strict=True)
    )
    ordinary = F(G**4, 24) * d + F(w * G**3, 6) * (E - F(25 * G, 48))
    assert (
        ordinary + F((G**4 - (G - a) ** 4) * (w - a), 24 * a) - F(w * G**3, 6) == degree
    )
    assert (
        prod(v for _, v in rows) * (sum(F(u, v) for u, v in rows) - F(25, 12)) / 24
        == points
    )

    z, m = populations(SCALE * 24 * G)

    def count(level, moved, graded):
        t = SCALE * (level * E - sum(u for u, _ in moved))
        b = SCALE * (level * G - sum(v for _, v in moved))
        c = SCALE * (level * (a * (E - 1) + G) - len(moved) * (a * E + w))
        assert t >= b >= 0
        if graded:
            assert (c - b) // a >= b
            assert 0 <= c - a * t <= b
        return sum(
            ((min(t, (c - j) // a) if graded else t) + 1) * z[j] - m[j]
            for j in range(b + 1)
        )

    for start in (10, 17, 20):
        values = [
            count(l, (), True) - count(l, ((d, w),), True)
            for l in range(start, start + 5)
        ]
        for _ in range(4):
            values = [v - u for u, v in pairwise(values)]
        assert values[0] == SCALE**5 * degree
        delta = sum(
            (-1) ** bits.bit_count()
            * count(start, [r for j, r in enumerate(rows) if bits >> j & 1], False)
            for bits in range(32)
        )
        assert delta == SCALE**5 * points
    print(
        (d, w),
        "degree",
        degree,
        "points",
        points,
        "cover",
        delta,
        "ceiling",
        ceil(isolated(2**29, d, w)),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for cell in CASES:
        check(*cell)
