"""Exact finite examples. Only Python's standard library is required."""

import argparse
from itertools import combinations_with_replacement, permutations
from math import comb, isqrt


def witness(p, U, L, A, B):
    assert all(p % t for t in range(2, isqrt(p) + 1))
    d = (p - 1) // 2
    parity = pow(-1, d, p)
    D = {i - j for i in U for j in U}
    H = d // 2
    # Use only coefficients of the right parity from the outset.
    exponents = list(range(d % 2, H, 2))
    wanted = {a - b: 1 for a in A for b in B}
    wanted.update({b - a: parity for a in A for b in B})

    def target(x):
        return wanted.get(x, pow(x, d, p))

    assert all(target(-x) == parity * target(x) % p for x in D)
    echelon = {}

    def add(row, t):
        row = [a % p for a in row] + [t % p]
        for i in range(len(row) - 1):
            h = row[i]
            if h == 0:
                continue
            if i not in echelon:
                u = pow(h, -1, p)
                echelon[i] = [v * u % p for v in row]
                return
            b = echelon[i]
            for j in range(i, len(row)):
                row[j] = (row[j] - b[j] * h) % p
        assert row[-1] == 0

    for x in sorted(D):
        for j in range(L):
            # Desired coefficient is target(x)*binom(d,j)/x^j.
            change = (target(x) - pow(x, d, p)) * comb(d, j) * pow(x, -j, p) if x else 0
            add(
                [comb(i, j) * pow(x, i - j, p) if i >= j else 0 for i in exponents],
                change,
            )
    pairs = {tuple(sorted((b - a, c - a))) for a, b, c in permutations(U, 3)}
    pairs.update((u, 0) for u in D if u)
    # Q=(1-uZ)(1-vZ), Q*A' = d*Q'*A for A=Q^d.
    for u, v in sorted(pairs):
        z = [1]
        for i in range(1, H):
            z.append(
                (
                    -(d - i + 1) * (u + v) * z[i - 1]
                    + (2 * d - i + 2) * u * v * (z[i - 2] if i >= 2 else 0)
                )
                * pow(i, -1, p)
                % p
            )
        rhs = -(target(-u) - pow(-u, d, p)) * pow(2, -1, p) if v == 0 else 0
        add([z[i] for i in exponents], rhs)
    a = [0] * len(exponents)
    for i in sorted(echelon, reverse=True):
        row = echelon[i]
        a[i] = (row[-1] - sum(z * t for z, t in zip(row, a))) % p
    coeff = {e: v for e, v in zip(exponents, a) if v}
    coeff[d] = 1
    F = [sum(v * pow(t, e, p) for e, v in coeff.items()) % p for t in range(p)]
    K = [pow(t, d, p) for t in range(p)]
    assert all(F[-i] == parity * F[i] % p for i in range(p))
    assert all(F[x] == target(x) for x in D)
    for x in D:
        for j in range(L):
            w = sum(
                v * comb(e, j) * pow(x, e - j, p) for e, v in coeff.items() if e >= j
            )
            assert w % p == (target(x) * comb(d, j) * pow(x, -j, p) % p if x else 0)
    assert sum(F) % p == 0
    assert all(sum(F[t] * F[t - k] for t in range(p)) % p == p - 1 for k in range(p))

    def cubic(f, i, j, k):
        return sum(f[t - i] * f[t - j] * f[t - k] for t in range(p)) % p

    for a, b, c in combinations_with_replacement(U, 3):
        assert cubic(F, a, b, c) == cubic(K, a, b, c)

    def cut(f):
        return sum((f[a - b] + 1) % p - 1 for a in A for b in B)

    assert cut(F) == len(A) * len(B)
    measured = len(echelon), cut(K), cut(F), sum(x not in (0, 1, p - 1) for x in F)
    assert measured == {2003: (164, -4, 16, 1980), 2017: (165, 6, 16, 1990)}[p]
    print(
        "p",
        p,
        "labels",
        len(U),
        "L",
        L,
        "rank",
        len(echelon),
        "cuts",
        cut(K),
        cut(F),
        "nonternary",
        sum(x not in [0, 1, p - 1] for x in F),
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so all field checks execute")
    A = [0, 1, 2, 3]
    B = [10, 11, 12, 13]
    for p in [2003, 2017]:
        witness(p, A + B, 10, A, B)
