"""Exact budgets for detecting rational branches at a generic projection."""

K = 1 << 29
N = K * 2
A = 553_650_580
J = A - K
E = N - A
M = 154095187621958656428822154526901524486
D = 100_000
R = 2 * D
TAU = R - D + 1
PLANE = 35


def sites(degree):
    return N * degree + PLANE * degree**2


def main():
    assert __debug__
    # Residual grid has size u = A+s. Verify Johnson with eta = 1/10000.
    u0 = A + J + 400_000
    assert (10_000 * A - u0) ** 2 > 10_000**2 * (K - 1) * u0
    assert 10_000 * A > u0
    assert 342 * u0**2 * 10_000**3 < (M - sites(E + 1)) * K
    # L = ceil(2u/s)-1.  The quotient (A+s)^2/s decreases until s = A.
    assert 0 < D < J < E < A
    assert 2 * (A + J) <= 68 * J
    assert 2 * (J - 68 * D) * 25**2 > J * 27**2
    height = 970_000_000_000
    assert 50 * (A + J) ** 2 <= height * J
    assert A - R - 3 * D >= K and J + 400_000 > J + D
    assert N + 67 * R < 2**254
    # First and second basis charts, one full-rank minor, grid basepoints.
    basis = (N + 3) * sites(N)
    # Content, Y-leading coefficients and separants, then all grid tests.
    assert 25 * N + 2 * height <= 2_000_000_000_000
    ordinary = sites(2_000_000_000_000) + N * sites(27 * N)
    # The same multiplicity is paid by every exceptional rational branch.
    raw = 2 * (R + 1) * (2 * R + 1) * height
    effective = (raw + TAU - 1) // TAU
    assert raw < 2**254
    assert basis + ordinary + 67 * N + sites(effective) < M
    print("exceptional polynomial degree at most", raw)
    print("detection order", TAU, "effective degree", effective)
    print("unaccounted labels", M - basis - ordinary - 67 * N - sites(effective))
    print("generic projected rank at least", 2 * J + D + 1)


if __name__ == "__main__":
    main()
