"""Integer certificates for square classes of transformed list messages."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: list_square_classes.py")

from math import gcd, isqrt, prod

if __package__:
    from .fourth_order_lists.list_power_classes import B, N, P
else:
    from fourth_order_lists.list_power_classes import B, N, P

A1, A2 = 2437, 242243
R = 1984995656740465093
S = 22373410911237213578226880503618900378439652157539
T = 27351358082197082613969291569216259631344318041
# Each row gives a primitive root witness and the complete factorization of p-1.
PROOFS = {
    R: (2, (2, 2, 3, 3, 661, 751, 23041, 4820747)),
    S: (2, (2, 409, T)),
    T: (3, (2, 2, 2, 5, 45080416343, 634981974071, 23887438886266407695167)),
    45080416343: (5, (2, 13, 397, 4367411)),
    634981974071: (7, (2, 5, 179, 317, 1119049)),
    23887438886266407695167: (5, (2, 3, 7, 11, 11, 41, 359, 319342427991877)),
    319342427991877: (2, (2, 2, 3, 47, 128339, 4411831)),
}


def prime(p):
    if p not in PROOFS:
        assert 2 <= p < 10**7 and all(p % i for i in range(2, isqrt(p) + 1))
        return
    g, factors = PROOFS[p]
    assert prod(factors) == p - 1 and pow(g, p - 1, p) == 1
    for r in set(factors):
        prime(r)
        assert gcd(pow(g, (p - 1) // r, p) - 1, p) == 1


def block(a, d, h, stride):
    """Charge elementary gaps across consecutive blocks spaced by stride."""
    r = h * a // N
    cost = r * h * a - r * (r + 1) * N // 2
    assert cost > 0 and 1 <= stride < h
    price = max(
        sum(j * (h - j) for j in range(i, h, stride)) for i in range(1, stride + 1)
    )
    return h - 1 + stride * (price * d // cost)


def limits(a, cap):
    count = B + 1 - N // a
    rank = ((count - 1) // cap).bit_length()
    bits = (rank - 1) // 2
    assert N // a <= cap and cap * 2 ** (rank - 1) < count <= cap * 2**rank
    assert cap * 4**bits < count <= cap * 4 ** (bits + 1)
    return cap, rank, bits


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert N == 2**30 and P % N == 1 and P + 1 == 2 * A1 * A2 * R * S
    for x in (A1, A2, R, S):
        prime(x)
    assert 1 < A1 < A2 < N // 2 < A1 * A2 < R < S
    for q, e, h, stride, uniform, special in (
        (2, 524287967, 3, 2, (4, 125, 62), (2, 126, 62)),
        (4, 794820609, 5, 1, (20, 123, 61), (4, 125, 62)),
        (8, 931135489, 11, 2, (68, 121, 60), (8, 124, 61)),
        (16, 1002438657, 23, 2, (260, 119, 59), (16, 123, 61)),
    ):
        a = N - e + 1
        d = N // q - 1
        assert 0 < 4 * d < 2 * N and d < a < N
        assert limits(a, block(a, d, h, stride)) == uniform
        excess = (q + 1) * a - N
        assert (
            excess > d and A1 * (excess - d) > q * d and A2 * (excess - d) > q * A1 * d
        )
        assert limits(a, q) == special
        deg = d // (q - 1)
        achieved = q if q < 16 else 15
        assert achieved * a <= N + (achieved - 1) * deg and (q - 1) * deg <= d
        if q == 16:
            assert q * a - N - (q - 1) * deg == 4
        print(q, a, uniform, special, "achieved", achieved)


if __name__ == "__main__":
    verify()
