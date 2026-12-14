"""Rational checks for jet-pole-resonances.md, using Python's standard library alone."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: jet_pole_resonances.py")

from fractions import Fraction as F
from itertools import product
from math import ceil

if not __debug__:
    raise RuntimeError("Enable assertions")
P = 10**75
grid = list(map(F, range(-3, 5)))

# Gauge changes, Laurent coefficient at m=-1, roots and exponent tests.
for m, w in product(grid, repeat=2):
    assert (m - 1) * w / 2 - m * w / 4 == (m - 2) * w / 4
    assert (m - 1) * (m - 2) * w / 6 - m * (m - 1) * w / 8 == (m - 1) * (m - 8) * w / 24
assert -F(1, 4) * (-F(1, 4)) - F(1, 4) == -F(3, 16)
for n in grid:
    if not n or n == -1:
        continue
    a = n / (n + 1)
    r = F(3)
    u = -r / n
    assert a * (r - u) == r and a * (u - r) == n * u
    for t in range(1, 6):
        t = F(t)
        for C in (F(0), F(1), F(7)):
            Y = -r * t / n + C * t ** (n + 1)
            z = -r / n + (n + 1) * C * t**n
            dz = n * (n + 1) * C * t ** (n - 1)
            assert Y * dz == a * (z - r) * (z - u)
            assert z * (n + 1) * t**n - dz * t ** (n + 1) == (n + 1) * t**n * (
                -r / n + C * t**n
            )
# m=n=-2 and G=z/c0
for z in grid:
    assert (3 - z * z) / 3 + z * z / 3 == 1
# m=n=-4
for z in grid:
    A = F(-2)
    V = A * (z * z - 1)
    f = V / 12 - (2 * A * z) ** 2 / 32 + V * 2 * A / 8 - z * (2 * A * z) / 8
    assert f == (A / 8 - F(1, 6)) * V

# Resonance at m=1. Compare coefficients of the top log.
for a in grid + [F(11, 12)]:
    k = (4 * a - 2) / 3
    assert 2 + 6 * k == 3 * k + 4 * a
    B0 = -F(1, 4)
    B1 = -(4 * a - 1) / 4
    B2 = -(6 * k * a - 4 * a + 1 - k) / 4
    assert B0 + B1 == -a and k * B0 + B1 + B2 == -6 * k * a / 4
    C1 = F(1, 6)
    C2 = (3 * k + 4 * a - 4) / 12
    assert C2 + 2 * C1 == (3 * k + 4 * a) / 12
    I1 = C1 - B0 * B1
    I2 = C2 - ((2 * B0 + 1) * B2 + B1 * B1) / 2
    assert I1 == F(11, 48) - a / 4
    if not I1:
        assert a == F(11, 12) and I2 == -F(35, 288)
print("Root exponents, exceptional trajectories and both logarithmic orders OK")


# Double-zero symbol, large-h obstruction and non-prime-field comparison.
for A in grid + [F(1, 3), F(3, 4), F(5, 6), F(4, 3)]:
    a = 2 * A - 1
    m = 2 * a
    p = A * (3 * A - 4) / 6
    q = -a * A / 2
    assert m * p - q == a * A * (6 * A - 5) / 6
    assert A / 3 - A**2 / 2 + A * (a - 1) / 2 == p
    assert A / 12 - A * A / 8 + A * (A - 1) / 4 == A * A / 8 - A / 6
    assert -F(1, 6) - A / 8 + (A + 1) / 4 == A / 8 + F(1, 12)
    g = A - 1
    k = A * A - 4 * A / 3
    assert 2 * k + (1 - 2 * g) * (A + F(1, 3)) == 1 - A / 3
    assert A * k + A * A / 3 - 4 * A * g / 3 - k * g == 0
    for i in range(4):
        G = 2 * A - F(2, 3) * (i + 1)
        r = A * G - A * (i + 1) / 3 + F(2, 3) * (-2 * A + i * (i + 1)) - k - i * G / 2
        assert r == (i - A) * (i + 1 - A)
    # Linear coefficient in [q^2]R. Inputs are b, Eb, E^2b, lambda,
    # the constant part of L(alpha) and H alpha_v.
    for n in range(6):
        b, e, f, l, d, h = [F(i == n) for i in range(6)]
        d += h
        J = A * b + 2 * d + e / 3 + A * l / 3
        r2 = (
            A * J
            + (b + l) * k / 2
            - (A * (e - 2 * A * l) - (b + l) * A / 2) / 3
            + F(2, 3) * (-d - 2 * A * b + f + g * (e - 2 * A * l))
            - (h + A * l)
            - (2 * k * b + (2 * A - F(4, 3)) * d + g * J + A * e + 2 * h + f / 3) / 2
        )
        if n in (0, 1, 2, 5):
            assert r2 == (f - e) / 2 - h
assert F(1, 3) / 8 + F(1, 12) == F(1, 8)
assert F(1, 3) / 8 - F(1, 6) != 0
assert 2 * 10**8 * 200 * (2 * 10**8 + 4) < 10**22
assert 2 * 10**8 * (200 * (2 * 10**8 + 4) + 2 * 10**8 * 10**22) < 10**40 < P
assert 10**14 - 8 * 10**8 > 10**12

k = 2**29
L = k + 4
R = 146759943553630590310599705471681762236


def vol(d, b, w):
    e = d - 1 + F(1, L) - b

    def v(j):
        H = F(3, 2) * (1 - j) if b == 1 else 1 + (b - 2) * j
        W = 8 - 3 * j - 2 * b * (1 - j) - (j if w == 1 else 1 - j if w == 2 else 0)
        E = e + (b - 1) * j
        assert W >= 2 * H and E >= W
        return 24 * H * (W * (E - W / 2) + (W - 2 * E) * H / 2)

    return (v(F(0)) + 4 * v(F(1, 2)) + v(F(1))) / 6


for d, U in zip(range(24, 28), (10**7, 8 * 10**6, 5 * 10**6, 3 * 10**6)):
    W, v = 355147, 645868
    phi = F(12**2, 288) * (12 * 12 * (d * W + 11 * v) + (36 * d - 25 * 12) * 11 * W)
    cof = ceil(F(8, 3) * (k + 80) ** 3 * phi)
    V = (4 * (d - 1) * 8**3 - F(11, 6) * 8**4) / 6
    hankel = ceil(V * L**3 * (12 * U + 70))
    vols = [vol(d, b, w) for b, w in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 0)]]
    logarithmic = ceil((60 * (d - 2 + F(1, L)) - 170) * L**4)
    n = cof + max(hankel, ceil(max(vols) * L**4), logarithmic)
    assert (
        n
        == (
            126157122102155564729587679313829885696,
            132676677354616093885315512832849364224,
            139196232607076623041043346351868842752,
            145715787859537152196771179870888321280,
        )[d - 24]
    )
    print(d, vols, cof, hankel, n, R - n)
    assert n < R
assert max(vols) == F(77913391691, 44739243)
