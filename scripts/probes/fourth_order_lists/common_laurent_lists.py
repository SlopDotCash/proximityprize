"""Integer checks for common-laurent-lists.md. Run with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb

N = 2**30
PRIME_COUNT = 31
ROWS = (
    # rate denominator, ceiling, L, quotient size, maximum number of patterns
    (2, 524287967, 6291473, 128, 23951146041928082866135587776380551750),
    (4, 794820609, 5242880, 128, 4299074680733907393985381161600),
    (8, 931135489, 4194304, 128, 614965786737727286400),
    (16, 1002438657, 2097152, 256, 142288257910903254700704000),
)


def prime_witnesses():
    """Find distinct Proth primes with witness 3, all admitting the grid."""
    scale = 2**128
    witnesses = []
    for b in range(scale - 1, scale - 10000, -2):
        p = b * scale + 1
        if pow(3, (p - 1) // 2, p) == p - 1:
            assert 0 < b < scale and b % 2 and (scale + 1) ** 2 > p
            assert 2**254 < p < 2**256 and (p - 1) % N == 0
            witnesses.append(b)
            if len(witnesses) == PRIME_COUNT:
                break
    assert len(set(witnesses)) == PRIME_COUNT
    assert witnesses[0] == 340282366920938463463374607431768211201
    assert witnesses[-1] == 340282366920938463463374607431768204301
    print("Proth witnesses", len(witnesses), witnesses[0], witnesses[-1])


def norm_check(moments, energy_bits):
    """Compare the squared cyclotomic norm exponents at every compression."""
    assert 0 < moments < N // 2
    for v in range(moments.bit_length()):
        size = 1 << v
        order = N // size
        tests = (moments // size + 1) // 2
        assert 1 <= tests <= order // 2
        assert 2 * 254 * PRIME_COUNT * tests > energy_bits * (order // 2)


def verify(rate, ceiling, expected_moments, expected_order, expected_count):
    k = N // rate
    s = N - ceiling + 1
    moments = (s - k) // 2
    assert moments == expected_moments
    # For rates below 1/2, use the support size until s reaches N/4.
    if rate == 2 or rate == 4:
        norm_check(moments, 31)
    else:
        assert s < N // 4
        norm_check(moments, 30)
        norm_check((N // 4 - k) // 2, 31)
    size = 1 << moments.bit_length()
    order = N // size
    assert order == expected_order and k % size == 0
    cap = min(order // 2, k // size + 1)
    count = comb(order, cap)
    assert count == expected_count and count < 2**126
    print(rate, s, moments, size, order, cap, count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    prime_witnesses()
    for row in ROWS:
        verify(*row)
