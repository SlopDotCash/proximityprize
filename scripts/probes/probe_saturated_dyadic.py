"""Exact spot checks for saturated-dyadic-supplement.md. No dependencies."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from fractions import Fraction as R


def verify_pair(n, d):
    m = n // 3
    assert n == 3 * m + 1 and 1 <= d <= m
    t = m + d + 1
    j = n - t
    E = (n - d) // 2
    assert m <= E <= j == 2 * m - d
    assert 3 * t - n - 3 * d == 2
    assert 2 * t - 1 - 4 * d >= 1
    assert sum((17 - i) * (2 * t - 1 - i * d) for i in range(5)) - 50 * n == 10 * d + 25
    assert n * n <= 12 * (t * t - n * d)
    if 8 * d <= n:
        assert 50 * t - 70 * d - 14 * n > 0
        assert t - 3 * d > 0
    else:
        assert 3 * (t - 1000) > n + 2 * d
    for b in (2, 3, 4):
        W = 2 * t - 2
        A = (2 * b - 2) * W - b * (b - 1) * d
        G = 16 * (2 * b - 2) - b * (b - 1)
        C = 2 * A * G + 32 * W
        assert A < 4 * n and G <= 96 and C <= 1024 * n
        assert A - (2 * n if b >= 3 else 0) < 2 * n - 1
        assert (
            G + 32 * b + R(2 * t * (G + 16) * n + n * (2 * C + 16 * n), t * t - n * d)
            < 30000
        )
    assert 8 * m - 2 * d - 2 * (n - 2 * m) < 2 * n - 1
    assert n + 2 * max(0, 2 * (j + 2) - n) < 2 * n - 1
    assert max(0, 2 * (n - E - 1) - n) <= d - 1
    assert 3 * (2 * E + 2) > 2 * n and 8 * (2 * j + 4) < 11 * n
    assert 2 * (j - m + 1) + 1 <= j + 2
    return E, j, 2 * j + 3


def exceptions():
    assert R(8, 11) * (1 - R(1, 2**30)) ** 5 > R(1, 2)
    assert (2**30 - 1) ** 6 > 11 * 2**155
    pairs = {
        (s, nu)
        for s in range(2, 6)
        for nu in range(30, 130, 2)
        if 0 <= 128 - (s - 1) * nu <= s
    }
    assert pairs == {(2, 126), (2, 128), (3, 64), (4, 42), (5, 32)}
    divisors = {
        (2, 128, 1): 59649589127497217,
        (2, 128, -1): 3,
        (3, 64, 1): 274177,
        (5, 32, 1): 641,
    }
    survivors = []
    for s, nu in sorted(pairs):
        n = 2**nu
        step = n // (s & -s)
        for a in range(n // step, 2 * n // step + 1):
            for sign in (1,) if s % 2 else (-1, 1):
                p = a * step + sign
                if not n - 1 <= p < 2 * n - 1:
                    continue
                rho = R(p**s, n * 2**128)
                if not R(2, 3) < rho < R(11, 8):
                    continue
                if s != 4:
                    assert a * step == n
                    f = divisors[s, nu, sign]
                    assert 1 < f < p and p % f == 0
                    continue
                assert a == 6 and rho > R(5, 4) and p > 4 * (n // 3)
                assert 4 * (n // 3) - 2 * (n // 8) + 3 < p**s // 2**128
                survivors.append((s, nu, p))
    assert len(survivors) == 2
    return survivors


if __name__ == "__main__":
    print("Candidates requiring only simple interpolation:", exceptions())
    for nu in range(30, 132, 2):
        n = 2**nu
        for d in (
            1,
            2,
            n // 16 - 1,
            n // 8 - 1,
            n // 8,
            n // 8 + 1,
            n // 4 - 1,
            n // 3,
        ):
            verify_pair(n, d)
    n = 2**30
    for denominator, prev in ((4, 894784857), (8, 1163220311), (16, 1297438041)):
        E, j, B = verify_pair(n, n // denominator - 1)
        assert B - prev == (2 if denominator == 8 else 0)
        print(f"1/{denominator}: E={E}, J={j}, B_max={B}, last first failure={B // 2}")
