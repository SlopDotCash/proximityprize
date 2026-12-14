"""Exact graded-base volumes for the half-rate linear cell in graded-volume.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_volume.py")


import json
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, factorial, prod

SCALE = 36
AXES = range(5)
# (coefficient of total degree, coefficient of positive degree, joint cap)
GRADINGS = {None: (1, 0, 15), 49: (3, 2, 49), 50: (2, 1, 32)}


def supports(mu):
    """Return the third grading and caps for H, S, R, B, C in order."""
    a, b, h = GRADINGS[mu]
    assert h == max(
        a * t + b * x
        for t in range(16)
        for x in range(min(t, 8) + 1)
        if mu is None or 3 * t + 2 * x <= mu
    )
    assert h == 15 * a + 2 * b
    level = (14, 5, h - a)
    rows = ((15, 8, h), (14, 4, h - a - b), level, (15, 9, h + b), level)
    for caps, weight in zip(rows[1:], (3, 1, 2, 1), strict=True):
        assert all(x <= weight * y for x, y in zip(caps, level, strict=True))
    return a, b, rows


def determinant(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j * x * determinant(tuple(row[:j] + row[j + 1 :] for row in matrix[1:]))
        for j, x in enumerate(matrix[0])
        if x
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def add(points):
    return tuple(map(sum, zip(*points, strict=True)))


def inequalities(mu):
    """Common row normals, including one redundant row on each summand."""
    a, b, rows = supports(mu)
    normals = tuple(tuple(-int(i == j) for j in AXES) for i in AXES) + (
        (1, 1, 1, 1, 1),
        (0, 1, 2, 3, 4),
        (a, a + b, a + b, a + b, a + b),
        tuple(3 * a + b * min(i, 3) for i in AXES),
    )
    bounds = []
    for d, w, h in rows:
        extra = 3 * a * d + min(b * w, 3 * (h - a * d))
        rhs = (0,) * 5 + tuple(SCALE * x for x in (d, w, h, extra))
        # Origin and every unit vector belong to the scaled support.
        assert all(max(row) <= r for row, r in zip(normals, rhs, strict=True))
        bounds.append(rhs)
    return normals, bounds


def bases(normals):
    """Precompute adjugates and signed determinants for every row basis."""
    for ids in combinations(range(len(normals)), 5):
        matrix = tuple(normals[i] for i in ids)
        det = determinant(matrix)
        if det:
            adj = [
                [
                    (-1) ** (i + j)
                    * determinant(
                        tuple(
                            row[:i] + row[i + 1 :]
                            for row in matrix[:j] + matrix[j + 1 :]
                        )
                    )
                    for j in AXES
                ]
                for i in AXES
            ]
            yield ids, adj, det


def vertices(normals, solvers, bounds):
    """Check exact Minkowski addition by decomposing every candidate vertex."""
    result = set()
    total = add(bounds)
    for ids, adj, det in solvers:

        def feasible(point, rhs, det=det):
            return all(
                (dot(row, point) - r * det) * det <= 0
                for row, r in zip(normals, rhs, strict=True)
            )

        pieces = [
            tuple(dot(row, [rhs[i] for i in ids]) for row in adj) for rhs in bounds
        ]
        point = add(pieces)
        if feasible(point, total):
            assert all(feasible(p, rhs) for p, rhs in zip(pieces, bounds, strict=True))
            assert all(x % det == 0 for p in pieces for x in p)
            result.add(tuple(x // det for x in point))
    return tuple(sorted(result))


def volume(normals, solvers, bounds):
    """Pull each face from its least vertex and sum exact simplex volumes."""
    points = vertices(normals, solvers, bounds)
    faces = [
        frozenset(i for i, p in enumerate(points) if dot(row, p) == r)
        for row, r in zip(normals, add(bounds), strict=True)
    ]

    def triangulate(face):
        vertex = min(face)
        if len(face) == 1:
            yield (points[vertex],)
            return
        pieces = {
            face & other for other in faces if vertex not in other and face & other
        }
        for piece in pieces:
            if not any(piece < larger for larger in pieces):
                for simplex in triangulate(piece):
                    yield (points[vertex], *simplex)

    total = 0
    for simplex in triangulate(frozenset(range(len(points)))):
        assert len(simplex) == 6
        edges = tuple(
            tuple(x - y for x, y in zip(row, simplex[0], strict=True))
            for row in simplex[1:]
        )
        value = abs(determinant(edges))
        assert value > 0
        total += value
    assert total > 0
    return Fraction(total, factorial(5) * SCALE**5)


@cache
def mixed_volume(mu=49):
    """Number of simple common zeros divided by the covering degree."""
    normals, bounds = inequalities(mu)
    solvers = list(bases(normals))
    total = sum(
        (-1) ** (5 - j) * volume(normals, solvers, subset)
        for j in range(1, 6)
        for subset in combinations(bounds, j)
    )
    assert (total * SCALE**5).denominator == 1
    assert total == {None: Fraction(6335, 2), 49: Fraction(6123, 2), 50: 3088}[mu]
    return total


def degree(mu=49):
    """Leading hypersurface term from the two simplex integrals."""
    a, b, _ = supports(mu)
    knots = tuple(Fraction(5, i) for i in range(1, 5))

    def spline(values):
        return sum(
            (x - 2) ** 4 / prod(x - y for y in values if x != y)
            for x in values
            if x > 2
        )

    tail = spline((*knots, 0))
    excess = spline(knots) / 4
    assert (tail, excess) == (Fraction(318, 625), Fraction(321, 500))
    ordinary = Fraction(625, 24) * (15 + Fraction(32, 5) * (14 - sum(knots) / 4))
    assert ordinary == Fraction(164875, 72)
    result = ordinary + Fraction(625 * b, 24 * a) * (
        2 * tail - Fraction(32, 5) * excess
    )
    assert result == Fraction({None: 164875, 49: 161011, 50: 161977}[mu], 72)
    return result


def isolated(k, mu=49):
    """Isolated-point charge before rounding."""
    assert k >= 6
    return degree(mu) * k**4 - mixed_volume(mu) * (k - 3) ** 4 / 6


def verify():
    return {
        ("ordinary" if mu is None else str(mu)): {
            "degree": str(degree(mu)),
            "mixed_volume": str(mixed_volume(mu)),
            "cover_points": int(mixed_volume(mu) * SCALE**5),
            "ceiling": ceil(isolated(2**29, mu)),
        }
        for mu in GRADINGS
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
