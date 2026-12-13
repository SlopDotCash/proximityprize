"""Check rational predictions at the BLS cutoff. Run with assertions enabled."""

from fractions import Fraction
from math import isqrt

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
N = 2**30
D = N // 2 - 1
A = 132 * 2**22 + 2451
CASES = [
    (1, 1, 10**12, "0.000806"),
    (1, 10**6, 10**10, "0.081"),
    (1, 10**6, 10**7, "57"),
    (1, 10**12, 10**8, "8.054"),
    (1, 10**18, 10**6, "806"),
    (2, 1, 10**12, "0.002148"),
    (128, 1, 10**12, "0.172"),
]


def main():
    assert __debug__
    assert N < 64 * (A - D)
    for depth, degree, b, slack in CASES:
        a = 2 * 10**21 if b == 10**7 else 2 * 10**36 // b
        size = (a + 1) * (b + 1)
        assert a >= max(2 * N + 65, 65 * b) and b >= 2
        assert B + 1 >= 65 * size and P > 4 * b * (b - 1) * D
        # Test the comparisons in the two rank regimes.
        assert 2 * N + 64 * (a + 2) <= 65 * (a + 1)
        assert N + 32 * (a + b) <= 65 * (a + 1)
        w = a + 1 + depth * degree * b
        bound = Fraction(w * (D * b + N * depth), size)
        assert bound < D + Fraction(slack)
        print(f"depth {depth} degree {degree} excess < {slack}")
    assert N - A - isqrt(int(N * (D + Fraction("0.081")) - A**2)) == 541645
    assert N - A - isqrt(N * (D + 57) - A**2) == 541586
    assert 65 * (2 * 10**21 + 1) * (10**7 + 1) * 10**8 < B + 1
    assert N * (D + Fraction("0.002148")) < A**2 * (1 + Fraction("0.939") ** 2)


if __name__ == "__main__":
    main()
