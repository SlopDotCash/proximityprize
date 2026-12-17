"""Exact rational checks. Run python3 -B scripts/probes/entropy_jets.py with assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt


def log_unit(x, terms=28):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    return lo, lo + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))


@lru_cache(None)
def log_bounds(x):
    j = x.bit_length() - 1
    y = F(x, 1 << j)
    return tuple(j * a + b for a, b in zip(log_unit(F(2)), log_unit(y)))


def prime(p):
    assert p > 2 and p % 2 and all(p % i for i in range(3, isqrt(p) + 1, 2))


def barrier(N, p, D, A, s, *, central=False):
    assert 0 <= s < D < A < N < p
    b = A + 1
    # Type bound log binomial(N,b) - (b-D+s)*log p
    margin = (
        N * log_bounds(N)[0] - b * log_bounds(b)[1] - (N - b) * log_bounds(N - b)[1]
    )
    margin -= log_bounds(N + 1)[1] + (b - D + s) * log_bounds(p)[1]
    if central:
        assert isqrt(N) ** 2 == N
        margin += (
            log_bounds(N + 1)[0]
            + log_bounds(3)[0]
            - log_bounds(4 * (2 * isqrt(N) + 1))[1]
        )
    assert margin > 0
    ratio = F(A * (b - D + s), p * (D - s))
    assert ratio < F(1, 18)
    return int(margin), int(10**6 * ratio) + 1


def run():
    n = 2**30
    p = 1073741827
    prime(p)
    Q = 3 * n + 1
    prime(Q)
    assert pow(5, 3 * n // 2, Q) == Q - 1
    # denominator, errors, direct and smooth orders, scale, prime, mean weight, shift-stable order
    for r, e, s, t, l, P, h, ss in [
        (2, 524287870, 23194164, 21398831, 515, 552977038333, 13879170, 34028784),
        (4, 794820609, 19091976, 17607738, 286, 307090161107, 12345152, 28246115),
        (8, 931135489, 11837154, 10822206, 199, 213674622587, 7634712, 17224146),
        (16, 1002438657, 8417401, 7784534, 147, 157840047899, 6180618, 12606630),
    ]:
        D = n // r - 1
        A = n - e + 1
        prime(P)
        print("1/" + str(r), "A", A, "integer log margin, ratio ppm upper")
        print("direct", s, barrier(n, p, D, A, s, central=True))
        print("smooth", t, barrier(n, Q, D, A, t, central=True))
        print(
            "mean weight through order D",
            h,
            barrier(l * (n - 2), P, l * D, l * A + (l - 1) * h, D),
        )
        l, P = (10, 10737418247) if r == 8 else (12, 12884901877)
        prime(P)
        H = (A * ss + 2 * D - ss - 1) // (2 * D - ss)
        assert ss < D
        print(
            "shift stable",
            ss,
            H,
            barrier(l * (n - 1), P, l * D, l * A + (l - 1) * H, ss),
        )
    for u in (16, 20, 26):
        s = 2**u
        L = u - 4
        z = 2 ** (L + 1) - 2
        delta = (s + F(z * z, 2 * (s - z))) / (s * L)
        assert delta < {16: 84077, 20: 63059, 26: 45861}[u] * F(1, 10**6)
        print(
            "half rate upper",
            s,
            "m=v",
            s * L,
            "slack <",
            F(int(delta * 10**6) + 1, 10**6),
        )


def small():
    # Exact summation of the row/column bound averaged by q^W, via its constant tail.
    count = 0
    for s in (1, 2, 3, 4):
        q = F(3, 4)
        for v, m, j in product(range(1, 5), range(1, 5), range(5)):
            mons = [
                (sum(a), sum(i * r for i, r in enumerate(a)))
                for a in product(range(v + 1), repeat=s + 1)
                if sum(a) <= v
            ]
            cutoff = s * v + j + v + m + 1
            lhs = 0
            for W in range(cutoff):
                cost = 0
                for y in range(-m - j, W + 1):
                    cost += sum(
                        w <= W and (w >= y if y > W - j else t + w - y < m)
                        for t, w in mons
                    )
                lhs += (1 - q) * q**W * cost
            # For W>=cutoff only the (enlarged) linear row count remains.
            lhs += q**cutoff * sum(
                cutoff - w - j + m - t + q / (1 - q) for t, w in mons
            )
            rhs = 0
            for t in range(v + 1):
                coeff = F(1)
                for i in range(1, s + 1):
                    coeff *= (1 - q ** (t + i)) / (1 - q**i)
                assert coeff == sum(q**w for tt, w in mons if tt == t)
                a = j + t - m
                cost = j + q * (q**j - 1) / (1 - q)
                cost += q ** (a + 1) / (1 - q) if a >= 0 else q / (1 - q) - a
                rhs += coeff * cost
            assert lhs == rhs, (s, v, m, j, lhs, rhs)
            count += 1
    print(count, "exact geometric averaging tests")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
    small()
