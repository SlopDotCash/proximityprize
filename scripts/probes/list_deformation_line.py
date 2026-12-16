"""Exact degree, rank and population checks for list-deformation-line.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from math import comb

if __package__:
    from .fourth_order_lists.list_power_classes import B, N, P
else:
    from fourth_order_lists.list_power_classes import B, N, P

M = 10**6
# Rate denominator, reference agreement count, degree increase, initial
# multiplicity, order-three multiplicity, weight cap and total jet degree cap.
ROWS = (
    (2, 723237755, 18599000, 6, 24, 10, 31),
    (4, 474165000, 11554000, 5, 32, 23, 55),
    (8, 310688799, 5539000, 4, 48, 44, 109),
    (16, 204298300, 1100000, 3, 57, 65, 168),
)


def columns(m, w, v):
    """The column orders in third-moment-orders.md with no fourth slot."""
    count = moment = rank = 0
    for ell in range(w // 3 + 1):
        for j in range((w - 3 * ell) // 2 + 1):
            for i in range(w - 3 * ell - 2 * j + 1):
                x = i + j + ell
                z = w - i - 2 * j - 3 * ell
                gain = min(3 * z, 3 * (i + 2 * z) // 4, i + j + z)
                for b in range(v - x + 1):
                    count += 1
                    moment += b + x
                    rank += max(0, m - b - min(3 * b, gain))
    return count, moment, rank


def verify_row(q, reference, s, m0, m, w, v):
    d0 = N // q - 1
    d = d0 + s
    t = reference - 1 - s
    h = t - d
    assert 3 < d0 < d < t < reference < N < P and 0 < w <= v < P
    cutoff = m0 * t
    a = (cutoff - 1) // d0
    source = sum(
        max(0, cutoff - i * d0 - j * d) for i in range(a + 1) for j in range(a + 1)
    )
    surplus = source - N * comb(m0 + 2, 3)
    assert 3 <= a < P and surplus > 0
    length = M * t
    assert d0 + d < cutoff and 3 * cutoff < 2 * length
    for delta in (2 * d0, cutoff):
        # Clear 4*d0*d in the conic comparison.
        cost = d0 * d * (2 * N + 3 * delta - 2 * d0 - 2 * d) * M * (M + 1)
        assert 2 * delta * (length - delta) ** 2 > cost
    free = length**3 - 6 * d0 * d * N * comb(M + 2, 3)
    assert free * (3 * d0 + h) > h * (length + h + 2 * d) ** 3
    nonlinear = a * ((length - 1) // d0 + a)
    z, moment, rank = columns(m, w, v)
    margin = m * t * z - d0 * moment - (N - h) * rank
    assert margin > 0 and moment >= rank > 0
    numerator = N - t + s
    denominator = t - d0
    assert numerator >= 2 * denominator > 0
    stages = sum(i * (1 + 2 * (d0 + 1) * (i - 1)) ** 3 for i in range(1, v + 1))
    line = (stages * numerator**3 + denominator**3 - 1) // denominator**3
    total = nonlinear + a * line
    assert total < B
    print(
        q,
        t,
        s,
        "primary",
        a,
        surplus,
        "jets",
        z,
        moment,
        rank,
        "margin",
        margin,
        "total",
        total,
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert N == 2**30 and B == 154095187621958656428822154526901524485
    for row in ROWS:
        verify_row(*row)


if __name__ == "__main__":
    verify()
