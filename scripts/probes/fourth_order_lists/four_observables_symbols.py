"""Exact symbol identities and small determinant controls for four-observables.md."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: four_observables_symbols.py")

from fractions import Fraction as F
from math import factorial


def add(*terms):
    z = [F(0)] * max(len(x) for x in terms)
    for t in terms:
        for i, c in enumerate(t):
            z[i] += c
    while len(z) > 1 and not z[-1]:
        z.pop()
    return tuple(z)


def mul(*terms):
    p = (F(1),)
    for t in terms:
        if type(t) in (int, F):
            t = (t,)
        z = [F(0)] * (len(p) + len(t) - 1)
        for i, a in enumerate(t):
            for j, b in enumerate(p):
                z[i + j] += a * b
        p = add(z)
    return p


def der(t):
    return tuple(i * a for i, a in enumerate(t) if i > 0) or (F(0),)


def det(mat):
    n = len(mat)
    a = [list(row) for row in mat]
    v = F(1)
    for i in range(n):
        h = next((j for j in range(i, n) if a[j][i]), None)
        if h is None:
            return F(0)
        if h != i:
            v = -v
            a[i], a[h] = a[h], a[i]
        v *= a[i][i]
        for j in range(i + 1, n):
            if a[j][i]:
                q = F(a[j][i], a[i][i])
                for k in range(i, n):
                    a[j][k] -= q * a[i][k]
    return v


def leading(V, K):
    V = tuple(map(F, V))
    K = tuple(map(F, K))

    def d(t, i):
        return add(mul(V, der(t)), mul(-i, K, t))

    B = mul(F(-1, 4), der(V))
    C = mul(F(1, 12), der(K), V)
    B1 = d(B, 1)
    B2 = d(B1, 2)
    C1 = d(C, 2)
    C2 = d(C1, 3)
    I = add(C, mul(F(-1, 2), add(mul(B, B), B1)))
    H = add(mul(-1, B, C), mul(F(1, 3), B, B, B), mul(F(-1, 6), B2))
    J = add(
        mul(F(1, 2), add(mul(C, C), mul(B, C1), mul(-1, C, B1))),
        mul(F(1, 12), add(C2, mul(2, B1, B1), mul(-1, B, B2))),
    )
    return (I, d(I, 2), H, J), d


def moment(V, K, sz=1, s=0):
    gs, d = leading(V, K)
    cols = []
    for e, g in zip((2, 3, 3, 4), gs, strict=True):
        seq = []
        for i in range(5 * sz - 1):
            seq.append(sum(c * s**k for k, c in enumerate(g)) / factorial(i))
            g = d(g, e + i)
        for j in range(sz):
            cols.append(seq[j : j + 4 * sz])
    return det(cols)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Low-degree identities in b. The terms have degree <= 4, and minors <= 6.
    for b in range(9):
        (f, g, h, j), d = leading((0, 1), (b, 1))
        assert f == (-F(4 * b + 1, 32), -F(1, 24))
        assert (len(g), len(h), len(j)) == (3, 3, 4) and not j[0]
        assert g[2] == h[2] == F(1, 12)
        assert add(h, mul(-1, g)) == mul(-F(4 * b + 1, 192), (8 * b + 1, 8))
        assert g[0] * h[1] - g[1] * h[0] == F((4 * b + 1) * (32 * b * b + 1), 9216)
        assert j[1] == F(24 * b * b - 14 * b + 1, 576) and j[3] == F(1, 24)
    print("polynomial identities OK")
    for a in (0, 1, 2, 3, F(-1, 4), F(3, 2)):
        for k in (2, 3, 4, 5):
            z = moment((0, 1), (a, 1), k, 1)
            # beta=1 yields a linear relation after multiplying by time, and
            # beta=-1/4 yields equal weight-three leading symbols.
            if a in (F(-1, 4), 1) and k >= 3:
                assert not z
            if a not in (F(-1, 4), 1):
                assert z

    for k in (2, 3, 4, 5):
        assert moment((1, 0, 0, 1), (0,), k, 1)
        assert not moment((1, 0, 1), (0,), k, 1)
    print("cubic positive and quadratic correlated controls OK")

    # A simultaneous target-type data test with dropped denominator degree.
    def series(p, q, n):
        z = []
        for i in range(n):
            z.append(
                (
                    F(p[i] if i < len(p) else 0)
                    - sum(q[j] * z[i - j] for j in range(1, min(i + 1, len(q))))
                )
                / q[0]
            )
        return z

    for u in range(2, 8):
        for dq in range(u + 1):
            h = 3 * u
            Q = tuple(range(1, dq + 2))
            Q3 = mul(Q, Q, Q)
            for e in (2, 3, 3, 4):
                p = tuple((i * i + 1) for i in range(h - e + 1))
                r = series(p, Q3, h * 4)
                assert all(
                    sum(Q3[j] * r[i - j] for j in range(len(Q3))) == 0
                    for i in range(h, 4 * h)
                )
    print("padded recurrences OK")
    A = 722343000
    D = 2**29 - 1
    r = 26 * D + 4 - 19 * A
    assert 0 < r == 234126690 < A and 20 * A + r == 27 * D + A - D + 4
    assert (
        max(
            21 * D + r - 2 + 4 * A - 4,
            21 * D + 4 * A - 4,
            11 * (A + D - 1),
            8 * (A + D - 1) + 6 * D - 3,
        )
        < 27 * D
    )
    assert 3 * 25 + 2 * 5 == 85 and 2 * 8 + 5 >= 21
    print("production example A,D,r,Delta", A, D, r, 27 * D)
    (f, g, h, j), d = leading((1, 0, 0, 1), (0,))
    assert (len(f), len(g), len(h), len(j)) == (5, 7, 7, 6)
    combo = add(h, mul(-F(11, 24), g))
    assert len(combo) == 4 and combo[-1] == F(3, 64)
    for a in range(2, 5):
        assert 4 * a * (a - 1) - a * a > 0 and 4 * a * (a + 1) - a * a > 0
    for d in range(1, 9):
        (f, *_), _ = leading((2, 7, 1), (5, -d))
        assert f[-1] == F(1, 8) + F(d, 6)
    print("nonlinear V checks OK")


if __name__ == "__main__":
    verify()
