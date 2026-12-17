"""Check projection ranks and all characteristic bounds by integer arithmetic."""

from math import comb

K = 2**29
A = 553_650_580
J = A - K
E = 2 * K - A
M = 154095187621958656428822154526901524486
H = J // 2


def up(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def check(r, order, m):
    assert 1 <= m <= J and r > 0 and order > 0
    d = order * (E + m)
    weight = up((r + 2) * d, m)
    threshold = up(128 * d, m)
    assert m > d // weight and threshold > 1 and m > d // threshold
    power = up(E, m - d // weight)
    lost = E // (threshold - 1)
    lines = up(E + lost, m - d // threshold)
    assert lost < J
    assert power * (m - d // weight) >= E
    assert lines * (m - d // threshold) >= E + lost
    # The weighted monomials cover ordinary ones by discarding the
    # remainder in the exponent of the challenge coordinate.
    residual_degree = power * d + threshold * up(H, weight) + H - 1
    row = comb(residual_degree + r + 1, r + 1)
    jets = comb(H + r, r + 1)
    residual = weight * row // jets
    line_degree = lines * d + J - lost - 1
    line_count = comb(line_degree + r, r) // comb(J - lost - 1 + r, r)
    assert max(residual_degree, line_degree, power * d * weight, d, order) < 2**254
    bound = d + residual + (E + 1) * line_count
    assert bound < M
    print(
        r,
        order,
        J - m + 1,
        "parameters",
        weight,
        threshold,
        power,
        lines,
        "population bound in parts per million",
        up(bound * 10**6, M),
    )
    return J - m + 1


def main():
    assert __debug__
    print("projections, degree, shifts")
    for r, degree in enumerate((1_300_000, 14_000, 700, 80, 16, 4, 1), 2):
        check(r, degree, 8_000_000)
    ninth = check(9, 1, 11_000_000)
    total = ninth
    for r, m in enumerate((1000, 1000, 15_000, 100_000, 500_000, 2_000_000, 5_000_000), 2):
        total += check(r, 1, m)
    print("sum with single projection", total + 2 * J + 100001)


if __name__ == "__main__":
    main()
