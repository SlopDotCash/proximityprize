"""Exact inequalities for sparse-transfer-obstruction.md. No external packages."""

import argparse
from fractions import Fraction
from math import comb, factorial

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O to enable all arithmetic checks")
    n, P = 2**30, 2**128
    D, M, s = 327680, 20000, 256
    assert 2 * D**2 == 200 * n
    assert Fraction(7, 10) ** 3 / 6 + Fraction(7, 10) ** 2 / 2 + Fraction(7, 10) + 1 > 2
    assert 258 * 7 < 200 * 10
    assert 2 * s * (2**129 * 2**256) ** s * 2**M < 2**130000 <= factorial(M)
    assert (s - 1) * (s - 3) + M < 86000
    assert (Fraction(1, 1000) - Fraction(1, 500**2)) * n - 3 * D - 1 > 86000
    assert 2**129 + 2**28 < 2**130
    assert 2**128 + 2**28 + 2**54 < 2 * P
    assert 4 * 2**129 * 2**29 * 2**30 + 2 * 2**58 * 2**60 + 2**30 < 2**191
    assert 86000 * comb(2**126, 2) > 2**266
    assert Fraction(86000, 8) == 10750
    bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    assert 2**254 <= bls < P * P

    def loss(q, k, t, R):
        b, r = divmod(R * t, n)
        J = (n - r) * comb(b, 2) + r * comb(b + 1, 2)
        return ((k - 1) * comb(R, 2) - J) // (q + 1 - n)

    for ratio, e in zip((2, 4, 8, 16), (520093693, 792723457, 926941185, 1000341505)):
        k = n // ratio
        t = n - e + 1
        assert k < t and (Fraction(t, n) + Fraction(1, 500)) ** 2 < Fraction(1, ratio)
        for tag, q in [("BLS", bls), ("upper control", P * P - 1)]:
            B = q // P
            g = loss(q, k, t, B + 1)
            # With B+g rows, do the direct pair-and-hit criteria still fail?
            assert 10750 <= g < 2**27
            assert loss(q, k, t, B + g) == g
            assert loss(q, k, t, B + g + 1) == g
            print("rate", ratio, "t", t, tag, "g", g)
    assert (
        2 * s * (2**129 * 2**256) ** s + 2 * 32 * 2 ** (129 * 8 + 256 * 9 * 32)
    ) * 2**M < 2**130000
    assert 8 * 31 + 7 * 5 + M < 86000
