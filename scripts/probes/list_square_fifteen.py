"""Check the period and Wronskian arithmetic in list-square-fifteen.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


if __package__:
    from . import list_square_classes as square
else:
    import list_square_classes as square


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    n, p, a, b = square.N, square.P, square.A1, square.A2
    assert n == 2**30 and p % n == 1
    assert p + 1 == 2 * a * b * square.R * square.S
    for value in (a, b, square.R, square.S):
        square.prime(value)
    assert 1 < a < b < n // 2 < a * b < square.R < square.S
    D = n // 16 - 1
    A = 71303168
    target = 16 * A - n
    assert target == D + 1 and 4 * D < 2 * n and n // A == 15
    e = 500
    assert 2 * n + 2 * e * D < p
    for t, small in ((a, 1), (b, a)):
        assert t % 2 == 1 and n % t
        bound = (15 * n + e * D) // (2 * e + 1) + (e + 15 * small) * (D // t)
        assert bound < target
        print("largest period, excess ceiling, required", t, bound, target)
    d = D // 15
    assert 0 < 15 * d <= D < p and d < A and 15 * (A - d) <= n - d
    assert square.limits(A, 15) == (15, 123, 61)
    print("attainment degree, unused sites, maximum", d, n - d - 15 * (A - d), 15)


if __name__ == "__main__":
    verify()
