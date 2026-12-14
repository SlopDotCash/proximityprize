"""Exact isolated quadratic graph bound in four-cap-graph.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: four_cap_graph.py")


from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, comb, lcm, prod

K = 2**28
COVER = 36000
EPS = F(1, 100)
CAPS = {
    "H": (23 + EPS, 35, 40, 11),
    "S": (22 + EPS, 31, 35, 7),
    "R": (23 + EPS, 38, 44, 12),
    "E": (22 + EPS, 34, 39, 8),
    "B": (21 + EPS, 27, 30, 3),
    "Z": (23 + EPS, 41, 48, 13),
}
COLUMNS = {
    "a": (1, 0, 0, 0),
    "b": (0, 0, 0, 1),
    "c": (0, 1, 0, 0),
    "d": (0, 0, 1, 0),
    "0": (1, 1, 1, 0),
    **{str(i): (1, 4, 5, i) for i in range(1, 5)},
}


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** i * row[0] * determinant(tuple(r[1:] for r in rows[:i] + rows[i + 1 :]))
        for i, row in enumerate(rows)
        if row[0]
    )


def boundary():
    """Check the diagonal chamber and the available generic values."""
    bases = {name: [] for name in CAPS}
    period = 1
    for labels in combinations(COLUMNS, 4):
        rows = tuple(COLUMNS[j] for j in labels)
        det = determinant(rows)
        if not det:
            continue
        period = lcm(period, abs(det))
        for name, degree in CAPS.items():
            coords = [
                F(determinant(rows[:i] + (degree,) + rows[i + 1 :]), det)
                for i in range(4)
            ]
            if min(coords) >= 0:
                assert all((COVER * x).denominator == 1 for x in coords)
                if name == "E":
                    assert min(coords) > 0
                bases[name].append(set(labels))
    assert period == 360 and COVER == period * EPS.denominator
    assert len(bases["E"]) == 22
    exceptional = set()
    for size in range(4, 10):
        for labels in combinations(COLUMNS, size):
            support = set(labels)
            available = {
                key
                for key, choices in bases.items()
                if any(b <= support for b in choices)
            }
            if "E" not in available:
                continue
            assert set("SRZ") <= available
            if "H" not in available:
                assert size - 2 < 4
                exceptional.add("".join(labels))
            elif size < 9:
                assert size - 5 < 4
            else:
                assert "B" in available
    assert exceptional == {"ad02", "a012", "ad012"}


def breaks(degree):
    t, c, d, _ = degree
    return F(c - t, 3), d - c, F(d, 5)


def polar(directions):
    """Polarize the degree-five volume in the chamber at E."""
    args = [CAPS[j] for j in directions]
    assert len(args) == 5
    value = (
        prod(w for _, _, _, w in args)
        * (sum(F(t, w) for t, _, _, w in args) - F(25, 12))
        / 24
    )
    for j, (s, sign) in enumerate(zip(breaks(CAPS["E"]), (-3, -1, 5), strict=True)):
        for i in range(1, 5):
            assert i * s != CAPS["E"][3]
            if i * s < CAPS["E"][3]:
                divisor = i * i * prod(v - i for v in range(1, 5) if v != i)
                value += sign * F(
                    prod(arg[3] - i * breaks(arg)[j] for arg in args), divisor
                )
    return value


@cache
def numerator(weights):
    """Clear each factor 1-q^i against 1-q^12 by a finite geometric sum."""
    result = [1]
    for i in weights:
        assert 12 % i == 0
        new = [0] * (len(result) + 12 - i)
        for j, v in enumerate(result):
            for t in range(0, 12, i):
                new[j + t] += v
        result = new
    return result


def coeff(n, weights):
    if n < 0:
        return 0
    power = len(weights) - 1
    return sum(
        v * comb((n - j) // 12 + power, power)
        for j, v in enumerate(numerator(weights))
        if j <= n and (n - j) % 12 == 0
    )


def excess(w, s):
    return sum(
        (-1) ** (i - 1)
        * coeff(
            w - i * (s + 1) - i * (i - 1) // 2,
            (1, i, i, *range(1, i), *range(1, 5 - i)),
        )
        for i in range(1, 5)
    )


def lattice(t, c, d, w):
    assert (c - t) % 3 == d % 5 == 0
    a, b, r = (c - t) // 3, d - c, d // 5
    assert 0 < a < b < r < w and 3 * a > w > 2 * a and 2 * b > w and 2 * r > w
    assert all(v % 12 == 0 for v in (w, a, b, r))
    return (
        (t + 1) * coeff(w, (1, 1, 2, 3, 4))
        - excess(w, 0)
        - 3 * excess(w, a)
        - excess(w, b)
        + 4 * excess(w, r)
        + excess(w, r + 1)
    )


def difference(directions, level):
    """Fifth backward difference from exact lattice counts on the cover."""
    total = 0
    for bits in product((0, 1), repeat=5):
        caps = [
            COVER
            * (
                level * CAPS["E"][j]
                - sum(
                    bit * CAPS[key][j]
                    for bit, key in zip(bits, directions, strict=True)
                )
            )
            for j in range(4)
        ]
        assert all(v == int(v) for v in caps)
        total += (-1) ** sum(bits) * lattice(*map(int, caps))
    return F(total, COVER**5)


@cache
def graph():
    """Bound regular trajectories for the isolated (23,11,2) case with grade ≤ 40."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (
        max(t + 3 * x for t in range(24) for x in range(t + 1) if t + 4 * x <= 40) == 35
    )
    for j, (raise_by, partial) in enumerate(
        zip((0, 3, 4, 1), (1, 4, 5, 4), strict=True)
    ):
        h, s, r, e, b, z = (CAPS[key][j] for key in "HSREBZ")
        assert s == h - partial and r == h + raise_by and e == s + raise_by
        assert b == s - partial and z == r + raise_by
        assert b + r == s + e and b + z == 2 * e
        assert 604 * e >= 2401 * COLUMNS["0"][j]
        assert all(COLUMNS[i][j] <= e for i in "01234")
    boundary()
    for w in range(17):
        lengths = [
            sum(v)
            for v in product(*(range(w // i + 1) for i in range(1, 5)))
            if sum(i * x for i, x in enumerate(v, 1)) <= w
        ]
        for s in range(w + 1):
            assert excess(w, s) == sum(max(0, x - s) for x in lengths)
    t0, t1, half_j = (polar(d) for d in ("HEEEE", "HSEEE", "HSREE"))
    for level in (2000, 3000):
        assert (t0, t1, half_j) == tuple(
            difference(d, level) for d in ("HEEEE", "HSEEE", "HSREE")
        )
    bound = (t0 + t1) * (K + 1000) ** 4 - half_j * (K + 396) ** 4 / 3
    assert 0 < bound < 29348 * K**4 < 2**254
    return bound


if __name__ == "__main__":
    charge = graph()
    print("T0, T1, J", polar("HEEEE"), polar("HSEEE"), 2 * polar("HSREE"))
    print("graph", charge, "ceiling", ceil(charge))
