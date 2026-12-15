"""Finite checks of Jacobi phases and the residual-product identity."""

import argparse
from cmath import exp, pi
from random import Random


def check(p, rng):
    g = next(
        x for x in range(2, p) if len({pow(x, i, p) for i in range(p - 1)}) == p - 1
    )
    logs = {pow(g, i, p): i for i in range(p - 1)}
    chars = [
        {0: 0, **{x: exp(2j * pi * (i * logs[x] % (p - 1)) / (p - 1)) for x in logs}}
        for i in range(p - 1)
    ]
    chi = {x: (-1) ** logs[x] for x in logs}
    c = [
        sum(chi[z] * theta[(1 - z) % p].conjugate() for z in logs) / (p - 1)
        for theta in chars
    ]

    def residual(H):
        P = {z: sum(c[i] * chars[i][(1 - z) % p] for i in H) for z in logs}
        m = sum(abs(c[i]) ** 2 for i in H)
        assert abs(sum(P[z] * chi[z] for z in logs) / (p - 1) - m) < 1e-10
        assert (
            abs(
                sum(abs(t) ** 2 for t in P.values()) / (p - 1)
                - m
                + abs(sum(c[i] for i in H)) ** 2 / (p - 1)
            )
            < 1e-10
        )
        return m, {z: chi[z] - P[z] for z in logs}

    for h in range(p):
        a, A = residual(rng.sample(range(p - 1), h))
        b, B = residual(rng.sample(range(p - 1), p - 1 - h))
        err = [
            sum(A[z] * B[x * pow(z, -1, p) % p] for z in logs) / (p - 1)
            - (1 - a) * (1 - b) * chi[x]
            for x in logs
        ]
        assert abs(sum(v * chi[x] for x, v in zip(logs, err))) < 1e-9
        assert max(abs(v) ** 2 for v in err) <= a * (1 - a) * b * (1 - b) + 1e-10
    return p * (p - 1)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run this check without -O")
    rng = Random(130)
    print("ratio checks", sum(check(p, rng) for p in [5, 7, 11, 13, 17, 29, 41, 67]))
