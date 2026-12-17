"""Exact scalar inequalities for the joint profile concentration argument."""

from fractions import Fraction as Q
from functools import lru_cache

from probe_mca_permuted_axes import BUDGET, NEEDED, UNIT, mass
from probe_padded_deep_mca import check


def theta(a):
    """Bound both tails from the second integer onward by a geometric series."""
    x = Q(1, 2**a)
    return 1 + 2 * x + 2 * x**4 / (1 - x**5)


def gaussian():
    pivot = Q(2)
    for _ in range(5):
        check(1 <= pivot <= 2, "quadratic coefficient")
        check(2 + 2 * pivot >= 4, "pivot")
        pivot = 2 * pivot / (1 + pivot)
    check(1 + pivot >= 2, "root pivot")
    bound = theta(6) ** 16 * theta(4) ** 15 * theta(2)
    check(bound < 16, "kernel Gaussian")
    print("Kernel Gaussian below", (1000 * bound).__ceil__(), "/ 1000")


def caps():
    # At most 64 points within squared radius 63.
    tail = sum(64 * 256 * Q(t + 1, 63) ** 64 / 2**t for t in range(63, 129))
    check(tail < Q(1, 2**37), "large shells")
    check(2**131 * (tail + Q(64, 2**33)) < 2**105, "first joint tail")
    check(2**115 + 2**105 < NEEDED, "small center forced")
    check((135 - 16 - 58) ** 2 > 4 * 16 * 58, "reverse triangle")
    check(2**131 * (tail + Q(64, 2**58)) < 2**94, "second joint tail")
    check(2**128 * (tail + Q(64, 2**32)) < 2**103, "odd tail")
    check(2**115 + 2**68 + 2**103 < NEEDED, "odd mask cap")
    print("Large shells times 2^37 below", (1000 * 2**37 * tail).__ceil__(), "/ 1000")


@lru_cache(None)
def cosine(z):
    # pi > 157/50 and the alternating Taylor upper bound at 157*z/12800.
    y = Q(157 * z, 12800) ** 2
    return max(Q(1), 2 - y + y**2 / 12)


def errors():
    total = Q(0)
    for a in range(256):
        for b in (0, 1):
            if not (a or b):
                continue
            prod = Q(1)
            for j in range(1, 128):
                prod *= cosine(abs((a * j + 128 * b + 128) % 256 - 128))
            total += prod
    check(total < 2**69, "square Fourier error")
    # The six levels of sibling blocks have 32 leaf blocks.
    counts = {0: 1}
    for h in range(1, 7):
        counts = {
            i: sum(counts.get(i - e, 0) ** 2 for e in (-1, 0, 1))
            for i in range(-h, h + 1)
        }
    check(max(counts.values()) == counts[0] == 2163685631571, "occupancies")
    lower = 512 * (NEEDED - 2**94) - total * 3 * counts[0]
    check(100 * lower > 6943 * UNIT, "dominant raw count")
    check(22024503564981021590000057315939037344 < lower, "nonseven")
    check(209 * 10**35 < lower, "imbalance")
    for omitted in (1, 2, 4, 8, 64):
        check(mass(omitted) < lower, "order")
    check(512 * NEEDED < mass(16) < mass(32), "both omissions possible")
    # One entry per distinct orientation with admissible completion.
    oriented = 22181161480005053046035142497402080000
    err = 2**69 * 3 * counts[0]
    m = 2**22
    pole = (oriented + err) // 512
    shifted = (mass(16) + err) // 512
    cap = ((m + 1) * pole + m * shifted) // 2453
    check(cap < BUDGET, "order 16 cannot carry the labels")
    print("Order 16 noncentral cap", cap)
    print("Dominant raw count times 1000 / 2^118 exceeds", int(lower * 1000 / UNIT))


if __name__ == "__main__":
    gaussian()
    caps()
    errors()
