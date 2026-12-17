#!/usr/bin/env python3
"""Check a simultaneous three-output linear test at the pinned BLS radii.

This reference implementation evaluates low-degree examples and checks exact
arithmetic at production parameters. It is not an optimized prover.
"""

from fractions import Fraction
from itertools import product

from replay_pinned_list_floors import N, P_BLS, ROWS

R = 2**128


def multiply(u, v, q, c):
    """Product in F_q[T]/(T^4-c), in increasing basis order."""
    out = [0] * 4
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            if i + j < 4:
                out[i + j] += a * b
            else:
                out[i + j - 4] += c * a * b
    return tuple(t % q for t in out)


def project(y, mask, q):
    """Apply [I_3 | mask] to a quartic extension element."""
    return tuple((y[i] + mask[i] * y[3]) % q for i in range(3))


def check_message(coefficients, z, mask, q=P_BLS, c=5):
    """One honest reply triple. Coefficients are in increasing degree order.

    The caller supplies the challenge. Use four independent uniform field
    elements for z and three more for mask. In the short-seed variant only
    z[3] changes to a uniform b-bit unsigned integer.
    """
    if len(z) != 4 or len(mask) != 3:
        raise ValueError("Expected four extension coordinates and three mask entries")
    y = (0, 0, 0, 0)
    for a in reversed(coefficients):
        h, i, j, k = multiply(y, z, q, c)
        y = ((h + a) % q, i, j, k)
    return project(y, mask, q)


def check_profile(row):
    q, k, cap = P_BLS, row["k"], row["budget"]
    e = row["floor"] - 1
    assert q % 4 == 1 and pow(5, (q - 1) // 2, q) == q - 1
    assert k * row["den"] == N == 2**30 and e + row["A"] == N
    assert 3 < k <= row["A"] and 0 < cap <= q // R

    # Cubing the nonnegative residual gives the maximum allowed probability
    # that a fixed nonzero vector is annihilated by the whole test.
    projection = Fraction(q, q - 1) ** 2
    residual = 1 / (R * projection) - Fraction(e + 1, q)
    assert residual > 0
    allowed = (residual / cap) ** 3
    assert Fraction(1, 2 * q**2) > allowed
    assert (R * cap) ** 3 > 2 * q**2
    assert Fraction(q + k - 1, q**4) <= allowed
    assert Fraction(k - 1, q) ** 3 > allowed
    assert Fraction(k.bit_length() - 1, q) ** 3 > allowed

    def bound(size):
        return Fraction(size + k - 1, size * q**3)

    bits = next(b for b in range(q.bit_length()) if bound(2**b) <= allowed)
    assert 0 < bits and 2**bits <= q
    assert bound(2 ** (bits - 1)) > allowed
    # ceil(log2(number of uniform seeds)) without a giant q^k power.
    support = ((k - 1) // 3) / allowed
    lower = (support.numerator + support.denominator - 1) // support.denominator
    support_bits = (lower - 1).bit_length()
    slack = (q - 1) ** 2 - R * q * (e + 1)
    assert (R * q * cap) ** 3 * (2**bits + k - 1) <= slack**3 * 2**bits
    print(f"1/{row['den']} | {e:,} | {bits} | {support_bits}")
    return bits, support_bits


def check_small_field():
    """Exhaustive small-field checks of the projection and root-count steps."""
    q, c = 5, 2
    assert pow(c, (q - 1) // 2, q) == q - 1
    elements = list(product(range(q), repeat=4))
    masks = list(product(range(q), repeat=3))
    zero = (0, 0, 0, 0)
    for y in elements:
        count = sum(project(y, r, q) == (0, 0, 0) for r in masks)
        assert count == (q**3 if y == zero else int(y[3] != 0))
    # Every nonzero quadratic or lower polynomial on both sample spaces.
    for a, b, d in product(range(q), repeat=3):
        if not (a or b or d):
            continue
        hits = [0, 0]
        for z in elements:
            square = multiply(z, z, q, c)
            y = tuple((d * square[i] + b * z[i] + a * (i == 0)) % q for i in range(4))
            assert check_message((a, b, d), z, (2, 3, 1), q, c) == project(y, (2, 3, 1), q)
            hits[0] += y == zero
            hits[1] += y == zero and z[3] < 2
        assert hits[1] <= hits[0] <= (2 if d else int(bool(b)))


def check_bls_arithmetic():
    # Independent algebraic controls on actual field elements, without a
    # production-length coefficient vector. T^4 = 5 in the chosen basis.
    q = P_BLS
    z, r = (0, 1, 0, 0), (3, 4, 5)
    assert check_message([0, 0, 0, 0, 1], z, r) == (5, 0, 0)
    assert check_message([0, 0, 0, 1], z, r) == r
    f, g = [q - 3, 4, 0, 5, 9], [7, q - 5, 1, 8, 2]
    point = (q - 1, 71, 303, 352)
    u, v = (check_message(h, point, r) for h in (f, g))
    for a in (0, 1, 27, q - 1):
        h = [(s + a * t) % q for s, t in zip(f, g)]
        assert check_message(h, point, r) == tuple((s + a * t) % q for s, t in zip(u, v))


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("rate | errors | extra bits after 6 uniform field draws | minimum support bits")
    assert [check_profile(r) for r in ROWS] == [(35, 792), (35, 791), (37, 790), (33, 789)]
    check_small_field()
    check_bls_arithmetic()
    print("Full and shortened seeds pass the 128-bit one-batch estimate.")
    print("Projection, polynomial, extension and linearity checks passed.")
