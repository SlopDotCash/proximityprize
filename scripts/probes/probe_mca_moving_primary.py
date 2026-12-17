"""Replay the two rank cases on the half-rate primary interpolation system."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil

import probe_mca_derivative_products as d
from probe_mca_derivative_products import (
    B,
    D,
    dot,
    k,
    mix,
    n,
    plus,
    projected,
    scale,
    sub,
)

A = 729172631
H = 4400
P = H, 146, 62, 184, 34, 57
rows = d.rows.copy()
assert rows[-1][0] == "P3"
rows[-1] = (*rows[-1][:3], 15300000, *rows[-1][4:])


def simple_polytope():
    """Check the six upper bounds and all lower faces over the rationals."""
    normals = [
        (1, 1, 1, 1, 1),
        (0, 1, 1, 1, 1),
        (0, 0, 1, 2, 3),
        (0, 1, 2, 2, 2),
        (0, 0, 0, 1, 2),
        (0, 0, 0, 2, 3),
    ] + [tuple(-int(k == j) for k in range(5)) for j in range(5)]
    bounds = P + (0,) * 5
    count = 0
    for subset in combinations(range(11), 5):
        matrix = [list(map(Q, normals[i] + (bounds[i],))) for i in subset]
        for j in range(5):
            pivot = next((a for a in range(j, 5) if matrix[a][j]), None)
            if pivot is None:
                break
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            matrix[j] = [t / matrix[j][j] for t in matrix[j]]
            for i in range(5):
                if i != j:
                    matrix[i] = sub(matrix[i], scale(matrix[i][j], matrix[j]))
        else:
            point = tuple(row[-1] for row in matrix)
            slack = [b - dot(a, point) for a, b in zip(normals, bounds, strict=True)]
            if min(slack) >= 0:
                assert slack.count(0) == 5
                count += 1
    assert count == 38


def ordinary():
    result = d.prices(A, primary_height=H, rows=rows, last=59)
    print("ordinary", result)
    assert result[2][1] == 59 and result[4][1:] == (54, 6, 16)
    return max(result[2][0], result[4][0])


def overhead():
    tau = Q(k * n, A)
    c2 = 3 * tau**2 + 2 * tau + 1
    c = 4 * k**3 + 2 * c2
    v = 146
    w = 4
    p4 = 3 * w**2 * (2 * H * v - v**2 - H * w) + Q(7 * w**4, 8)
    p5 = mix(*[(H, v, 64)] * 5)
    small = c * p4 + c2 * 6 * H * v * w + (2 * tau + 1) * 2 * H * v
    return ceil(40 * H + small + 3 * c2 * p5)


def high():
    values = d.costs(62, 17, 34, 28, 57, m=108, V=146, Fcap=184)
    N, J, R = [(H + 1) * u - v for u, v in zip(*values, strict=True)]
    net = 108 * A * N - D * J - n * R
    gamma = A - D
    rank = ceil(Q(net, gamma))
    assert gamma * (rank - 1) < net <= gamma * rank
    assert rank > 4 * (H + 1) * 147
    print("dimension", N, J, R, net, gamma, rank)

    z = mix(*[P] * 5)
    d.recurrence(P)
    row = projected(P, P)
    full = dot(P, row)
    small = dot((H, 146, 2, 148, 1, 2), row)
    print("volumes", z, full, small)
    fixed = overhead()
    shortened = ceil((k + 4) ** 3 * (full + small) / 2) + fixed

    # Check the nef comparisons for the first three summands of W.
    u, rho = (1, 1, 3, 2, 2, 3), (1, 1, 4, 3, 3, 5)
    G = plus(P, sub(rho, u))
    E = sub(G, u)
    for y in (E, sub(P, u), sub(E, rho), G):
        d.chamber(sub(scale(5, y), scale(4, P)))
    assert Q(11, 4) * Q(4, 5) ** 3 >= Q(7, 5)
    delta, t = Q(1, 10), Q(3, 20)
    assert all(x <= delta * y for x, y in zip((5, 4, 6, 7, 3, 5), P, strict=True))
    assert z * (delta**5 + ((t + delta) ** 5 - delta**5) / t) < 120 * rank
    moving = ceil((k + 4) ** 3 * (full - Q(7, 5) * t * z)) + fixed
    print("overhead", fixed, "shortened", shortened, "moving", moving)
    return max(shortened, moving)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    simple_polytope()
    d.intermediate(A, rows)
    d.singles(A)
    d.terminal(A)
    worst = max(ordinary(), high())
    assert worst == 152968725117636410060394955553767001131 <= B
    print("maximum", worst, "room", B - worst)
    print("first failure at least", n + 1 - A)


if __name__ == "__main__":
    main()
