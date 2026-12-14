"""Exact fourth-moment calculations for sixteenth-coset-moments.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: sixteenth_coset_moments.py")


from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128


def multiply(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        if x:
            for j, y in enumerate(right):
                out[i + j] += x * y
    return out


def dyadic_power(poly, levels):
    for _ in range(levels):
        poly = multiply(poly, poly)
    return poly


def diagonal(pair, levels):
    """Sum and joint diagonal weights on 2**levels antipodal pairs."""
    total = 0
    for j in range(levels + 1):
        # Product over characters of order 2**j, counted with multiplicity.
        row = dyadic_power(pair, levels - j)
        value = row[len(row) // 2]
        if j == 0:
            plain = value
        total += max(1, (1 << j) // 2) * value
        if j < levels:
            opposite = [(-1) ** i * x for i, x in enumerate(pair)]
            even = multiply(pair, opposite)
            assert not any(even[1::2])
            pair = even[::2]
    assert total % (1 << levels) == 0
    return plain, total >> levels


def check_toy(pair, num, den):
    """Directly enumerate two forward copies on the eight-site group."""
    hist = Counter()
    for slots in product(range(3), repeat=8):
        folded = tuple(slots[i] - slots[i + 4] for i in range(4))
        size = sum(slots)
        phase = sum(i * r for i, r in enumerate(slots)) % 8
        hist[folded, size, phase] += (
            2 ** slots.count(1) * num**size * den ** (16 - size)
        )
    assert sum(x * x for x in hist.values()) == diagonal(pair, 2)[1]


def moments(num, den):
    """Scale every slot by den. The moment has 512 slots."""
    assert 0 < num < den
    a, b, c = [
        sum(
            comb(2, i) * comb(2, j) * num ** (i + j) * den ** (4 - i - j)
            for i in range(3)
            for j in range(3)
            if i - j == d
        )
        ** 2
        for d in range(3)
    ]
    pair = [c, b, a, b, c]
    check_toy(pair, num, den)
    plain, joint = diagonal(pair, 6)
    square = dyadic_power([x * x for x in pair], 5)[64]
    energy = [0] * 17
    for i, j in product(range(5), repeat=2):
        energy[(i - j) ** 2] += (
            comb(4, i) * comb(4, j) * num ** (i + j) * den ** (8 - i - j)
        )
    assert energy[0] == sum(pair)
    # G = E^64 gives E G' = 64 E' G. Keep only four nonconstant terms.
    dist = [energy[0] ** 64]
    for degree in range(1, 1025):
        value = sum(
            (65 * i - degree) * energy[i] * dist[degree - i]
            for i in (1, 4, 9, 16)
            if i <= degree
        )
        coeff, remainder = divmod(value, degree * energy[0])
        assert coeff >= 0 and remainder == 0
        dist.append(coeff)
    assert sum(dist) == (num + den) ** 512
    tail = sum(dist[250::2])
    return [
        int(Fraction(value + tail, den**478 * num**34))
        for value in (plain, joint, square)
    ]


def verify():
    n, k, h = 2**30, 2**26, 2**21
    assert n == 512 * h and 34 * h == k + 2 * h == 71303168 and n - 34 * h == 1002438656
    assert BLS % n == 1 and 249**32 < BLS < 250**32 and 512**16 < BLS
    plain = moments(144, 1000)[0]
    joint = moments(142, 1000)[1]
    square = moments(141, 1000)[2]
    caps = (plain, joint, 512 * joint, square)
    assert caps == (
        1117327901194493854433028163786932830,
        19186635996035279680523938476322227,
        9823557629970063196428256499876980224,
        1953784530035374704920294692865370,
    )
    assert tuple(BUDGET // x + 1 for x in caps) == (138, 8032, 16, 78871)
    for cap, bits in zip(caps, (120, 114, 123, 111)):
        assert cap < 2**bits < BUDGET
        print(cap, BUDGET // cap + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    verify()
