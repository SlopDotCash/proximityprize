"""Exact rank reduction at 727,890,000 agreements. Run with Python 3.12.

Use the two mixed interpolation shapes of probe_mca_clipped_rank. Charge
orders of the fixed factors by polar intersections. Upper bound the sum
of ranks across the levels, then restrict a simultaneous fixed product.
The geometry, the vanishing argument and the terminal comparison are separate.
"""

from fractions import Fraction as Q
from math import ceil, isqrt

from probe_mca_clipped_rank import (
    AUX,
    PRIMARY,
    B,
    D,
    K,
    N,
    P,
    dot,
    moments,
    volume4,
    volume5,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = 727_890_000
GAMMA = A - D
H = 14_084
THETA = Q(N * K, A)
C1 = 2 * THETA + 1
C2 = 3 * THETA**2 + C1
DEGREES = (49, 47, 44, 41, 38, 35, 31, 27, 22, 16, 8)
HEIGHTS = (1640, 1601, 1561, 1521, 1462, 1422, 1382, 1323, 1263, 1203, 1144)
# Index cap, auxiliary height, alpha, lambda, u, v (last four in thousandths).
ROWS = (
    (45, 120000, 570, 3680, 278, 770),
    (60, 110000, 870, 4000, 256, 750),
    (75, 90000, 930, 4300, 240, 730),
    (86, 87000, 975, 4800, 214, 715),
)


def system(shape, h):
    """The signed column count is a lower bound even when D*t >= m*A."""
    assert h >= shape.v and shape.m * A < P
    n, j, r, j2, rj = moments(shape)
    columns = (h + 1) * n - j
    net = shape.m * A * columns - D * ((h + 1) * j - j2) - N * ((h + 1) * r - rj)
    return columns, net


def gradient(base):
    """Coefficients of [base^4, -] / P5(base)."""
    a, b, c = base
    v = volume5(base)
    nums = (
        (720 * b - 330 * c) * c**3,
        720 * (a - b) * c**3,
        c**2 * (1080 * b * (2 * a - b) - 1320 * a * c + 425 * c * c),
    )
    coeff = tuple(x / (1080 * v) for x in nums)
    assert min(coeff) > 0 and dot(coeff, base) == 1
    return coeff


def allowance(w, unused, h, alpha):
    a, b, c = H, PRIMARY.v, unused + 2
    low = ceil(
        1000 * a
        + (4 * K**3 + 2 * C2) * volume4((a, b, c))
        + 6 * C2 * a * b * c
        + 2 * C1 * a * b
    )
    y = h + H, AUX.v + b, AUX.w + PRIMARY.w + 2
    assert all(5 * i <= j for i, j in zip((H, b, w), y, strict=True))
    extra = ceil(100 * h + 4 * C2 * volume5(y) / 5)
    amount = low + extra + ceil(B * alpha)
    assert amount < B
    return ceil(10**6 * Q(amount, B))


def rank_sum(population, z, lam, beta, vol):
    """Enclose the critical q by dyadic square root bounds.

    At the maximum q=min(L/z,q0). Round q down in the numerator and
    q0 up in the denominator for x. The cap by z is independent.
    """
    scale = 2**50
    disc = 16 * lam**2 - 15 * beta
    root = isqrt(int(disc * scale**2))
    left = (4 * lam - Q(root + 1, scale)) / 3
    right = (4 * lam - Q(root, scale)) / 3
    assert 0 < left < right < lam and right**2 < beta
    assert (
        3 * left**2 - 8 * lam * left + 5 * beta
        >= 0
        >= 3 * right**2 - 8 * lam * right + 5 * beta
    )
    total = 0
    for level in range(1, ceil(lam * z)):
        x = min(z, (lam * z - level) / (lam - right))
        q = min(left, level / z)
        total += min(population, int(vol * x**5 * (1 - q * q / beta) ** 4 / 120))
    return total


def reduction(row, unused):
    w, h, *values = row
    alpha, lam, u, v = (Q(i, 1000) for i in values)
    ppm = allowance(w, unused, h, alpha)
    base = H, PRIMARY.v, w
    vol = volume5(base)
    coeff = gradient(base)
    a, b, c = coeff
    p0 = c + (a + b) / 3
    z = dot(coeff, (h + 5, AUX.v + 4, AUX.w + 6))
    kappa = Q(35, 12) + Q(1, 4 * w)
    beta = kappa * (K + 4) ** 3 * vol / (alpha * B)
    small = 4 * K**3 * vol / (alpha * B)
    ratio = max(Q(125000, H), Q(AUX.v, PRIMARY.v), Q(AUX.w, w))

    def pad(y):
        return y + 2 * (a + b) * y / (3 * p0) + 3 * (a + b + c)

    assert a + b >= Q(1, 1000) and Q(1, 1000) < u < v and 45 <= w <= PRIMARY.w
    # Small factors, the regular cap and simultaneous fixed powers.
    for y in (Q(1, 1000), u):
        debit = small * pad(y) ** 4
        assert lam * y - debit >= y / (45 * p0 * alpha)
        assert lam * y > (1 + ratio) * debit
    # Polar first moment via the small graph, then the primary graph.
    for y in (u, v):
        assert lam**2 * y - lam >= small * pad(y) ** 5 / y
    assert lam**2 > beta and (lam**2 - beta) * v >= lam
    pop, net = system(AUX, h)
    total = rank_sum(pop, z, lam, beta, vol)
    margin = net - GAMMA * total
    assert margin > 0
    print(
        "polar",
        w,
        "spare index",
        unused,
        "rank sum",
        total,
        "surplus",
        margin,
        "ppm",
        ppm,
    )
    return ppm


def corner(h, height, degree, index):
    """C^L consumes L times each maximum and at least L last letters."""
    pop, net = system(AUX, h)
    last = min(h // height, AUX.v // degree, AUX.w // index, AUX.last)
    total = 0
    for level in range(1, last + 1):
        a = h + 5 - level * height
        b = min(a, AUX.v + 4 - level * degree)
        c = min(AUX.w + 6 - level * index, 3 * b)
        total += min(pop, int(volume5((max(a, c), max(b, c), c)) / 120))
    margin = net - GAMMA * total
    assert margin > 0
    print("exclude", h, height, degree, index, margin)
    return margin


def main():
    assert 7 * H < K and D * PRIMARY.v < PRIMARY.m * A
    assert AUX.v * D >= AUX.m * A > (AUX.v - 1) * D
    assert system(PRIMARY, H - 1)[1] <= 0 < system(PRIMARY, H)[1]
    print("primary", system(PRIMARY, H), "budget", B)
    top = 0
    low = 0
    for row in ROWS:
        assert low <= row[0] <= PRIMARY.w
        top = max(top, reduction(row, PRIMARY.w - low))
        low = row[0] + 1
    assert low == PRIMARY.w + 1 and top == 985891
    margins = [corner(125000, 5, 5, 14)]
    for w, (d, h) in enumerate(zip(DEGREES, HEIGHTS, strict=True), 3):
        margins.extend(
            (corner(24000, h + 1, (w + 2) // 3, w), corner(125000, d + 1, d + 1, w))
        )
    assert len(margins) == 23
    print("maximum ppm", top, "minimum corner surplus", min(margins))


if __name__ == "__main__":
    main()
