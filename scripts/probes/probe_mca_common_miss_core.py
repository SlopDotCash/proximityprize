"""Exact parameter inequalities for the common-miss alternative."""

from fractions import Fraction

K = 1 << 29
N = K * 2
A = 553_650_580
J = A - K
E = N - A
M = 154095187621958656428822154526901524486
MIN_S = 17_300_000
WIDE = 110_000_000
GAIN = 440_000


def plane(deg):
    return N * deg + 35 * deg**2


def check(start, d, g, order, ell, height):
    """The gap is concave in the grid excess. Check both endpoints."""
    assert 0 < order <= ell
    assert 0 <= g < J and d + g <= MIN_S and start > 2 * (d + g)
    for s in (start, E):
        h = Fraction(2 * (s + g + 1), g + 1) + 1 if g else s + 1
        assert h <= N
        free = (ell + 1) * (2 * order * (s - g) - ell * (d + g))
        free *= (height + 1) * (height + 2)
        cost = (A + s) * order * (order + 1)
        cost *= (height + ell * h + 1) * (height + ell * h + 2)
        assert free > cost
    assert E + g <= K and order * E + 2 * ell * (d + g) < 2**254
    # All rank charts, absence of grid basepoints, specialization
    # tests for the two chosen columns and grid tests for factors.
    exclusions = (5 * N + 10) * plane(3 * N)
    exclusions += N * plane(height + ell * N)
    exclusions += plane((2 * ell + 1) * height)
    q = d + g + 1
    degree = 2 * (2 * q - 1) * (4 * q - 3) * ell * height
    assert degree < 2**254
    principal = plane((degree + q - 1) // q)
    johnson = (342 * (A + MIN_S) ** 2 * 10**18 + K - 1) // K
    total = exclusions + principal + ell * johnson
    assert total < M
    print("range from", start, "allowance", d, "population margin", M - total)


def main():
    assert __debug__
    u = A + MIN_S
    assert 10**6 * A > u and (10**6 * A - u) ** 2 > 10**12 * (K - 1) * u
    assert 342 * u**2 * 10**18 < K * (M - plane(E + 1))
    assert J + GAIN < MIN_S and 2 * J < WIDE
    assert J - 30_000 > GAIN
    assert E - WIDE + 1 == 410_091_245
    check(MIN_S, GAIN, 30_000, 12, 395, 500_000_000)
    check(WIDE, J - 1, 160_000, 20, 112, 50_000_000)
    check(WIDE, 160_000, 0, 1, 10, 6_000_000_000)
    print("exceptions to complete containment", plane(E + 1))
    print("exceptions with J outside hits", plane((K + GAIN) // (GAIN + 1)))


if __name__ == "__main__":
    main()
