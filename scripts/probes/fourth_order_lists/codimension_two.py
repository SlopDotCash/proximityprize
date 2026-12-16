"""Order-four obstruction in codimension two. Run with Python 3.

These bounds exclude the solutions of common factors of multiplicity l
or higher. See docs/research/proximity-gap/codimension-two-jets.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: codimension_two.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")


from fractions import Fraction
from math import prod

if __package__:
    from .repeated_derivatives import BLS, N
else:
    from repeated_derivatives import BLS, N


def cost(den, A, W, v, l, b, *, pinned=False):
    k = N // den
    J = 10 * v + b * W
    P1, P2, P3 = [
        prod(Fraction(N - k + i, A - k + i) for i in range(1, j + 1)) for j in (1, 2, 3)
    ]
    if pinned:
        assert b >= 10 and v >= l
        P1, P2, P3 = [Fraction(N, A)**j for j in (1, 2, 3)]
    M = prod(10 + i * b for i in range(5))
    w = 10 + 4 * b
    D = w + k * (b + 2 * J)
    low = J**3 * (D**2 * P2 + J * D * P1 + J**2) / M
    U = Fraction(2 * J, l)
    E = w + k * (b + U - w)
    B = w + k * (b + 2 * (U - w))
    high = (
        U**2
        * (E**2 * (E + 3 * k * (U + b)) * P3 + U * (B**2 * P2 + U * B * P1 + U**2))
        / M
    )
    w3 = 10 + 3 * b
    E3 = w3 + k * (b + U - w3)
    B3 = w3 + k * (b + 2 * (U - w3))
    V = 2 * v // l
    lower = P3 * (
        (U * E3**2 * (E3 + 3 * k * (U + b)) + V * U**2 * B3**2) * w / M
        + V * (V + 1) * (1 + 2 * k * (V - 1)) ** 2
    )
    return low + high + lower, low


def layers(m, W, v):
    F = [0] + [1] * (m + W + 2)
    for i in range(1, 5):
        for j in range(i + 1, len(F)):
            F[j] += F[j - i]
    P = [0]
    for a in F:
        P.append(P[-1] + a)
    signs = [(-1) ** bin(i).count("1") for i in range(16)]
    for t in range(v + 1):
        shifts = [0]
        for i in range(1, 5):
            shifts += [j + t + i for j in shifts]

        def count(j, table):
            if j <= 0:
                return 0
            if j <= t + 1:
                return table[j]
            return sum(
                signs[i] * table[max(0, j - x)]
                for i, x in enumerate(shifts)
            )

        a = count(W + 1, F)
        if t >= m + W:
            yield a, 0
            continue
        lo, hi = t - m, W + 1
        while lo + 1 < hi:
            y = (lo + hi) // 2
            if count(m + y - t, F) - count(y - t, F) + count(y, F) > a:
                hi = y
            else:
                lo = y
        yield (
            a,
            count(m + hi - t, P)
            - count(hi - t, P)
            + (W + 1 - hi) * a
            - count(W + 1, P)
            + count(hi, P),
        )


# den, m, W, v, multiplicity l, b, A, L, rank allowance, source
PROFILES = (
    (
        2,
        2330,
        1601,
        3110,
        30,
        47,
        723970685,
        1681425800869,
        17703153093236396,
        19008615892886839420589917,
    ),
    (
        4,
        2330,
        2202,
        4102,
        32,
        46,
        475402926,
        1101272824914,
        52750564278261367,
        56640487105235453174387670,
    ),
    (
        8,
        2850,
        3249,
        6585,
        39,
        52,
        312535996,
        883951493696,
        335658704321552491,
        360410789420403170576798562,
    ),
    (
        16,
        2850,
        3734,
        8714,
        37,
        60,
        206969653,
        584828520867,
        546480556776579697,
        586779029815952220043669782,
    ),
)


def verify(den, m, W, v, l, b, A, L, rank, source):
    k = N // den
    assert 6 <= k <= A <= N and 4 <= l <= m and l**3 <= 54 * (l - 3) ** 2
    assert v * (k - 1) < L and L + (l - 1) * (A - k + 1) <= m * A
    J = 10 * v + b * W
    assert l * J < BLS and 2 * J >= l * (10 + 4 * b)
    actual = upper = 0
    for t, (count, r) in enumerate(layers(m, W, v)):
        actual += count * (L - (k - 1) * t)
        upper += r
    assert actual == source and upper == rank and N * rank + L < source
    total, low = cost(den, A, W, v, l, b)
    assert total < BLS
    print(
        "den",
        den,
        "errors",
        N - A,
        "multiplicity",
        l,
        "maximal degrees",
        v // l,
        W // l,
        "surplus",
        source - N * rank,
        "budget",
        BLS,
        "cap",
        -(-total.numerator // total.denominator),
        "low",
        -(-low.numerator // low.denominator),
    )


def small_control():
    for m in range(1, 9):
        for W in range(10):
            for t, (count, r) in enumerate(layers(m, W, 10)):
                weights = [
                    a + 2 * b + 3 * c + 4 * d
                    for d in range(t + 1)
                    for c in range(t - d + 1)
                    for b in range(t - d - c + 1)
                    for a in range(t - d - c - b + 1)
                ]

                def C(j):
                    return sum(x < j for x in weights)

                assert C(W + 1) == count
                assert r >= sum(
                    min(count - C(y), C(m + y - t) - C(y - t))
                    for y in range(t - m + 1, W + 1)
                )


if __name__ == "__main__":
    small_control()
    for profile in PROFILES:
        verify(*profile)
