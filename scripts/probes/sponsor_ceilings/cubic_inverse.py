#!/usr/bin/env python3
"""Exact N=16 cubic-locator inverse checks, standard library only."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter


def run(N=16):
    m = N // 2
    zero = (0,) * m
    one = (1,) + (0,) * (m - 1)

    def mul_z(a, j):
        out = [0] * m
        for i, c in enumerate(a):
            q, r = divmod(i + j, m)
            out[r] += c * (-1 if q % 2 else 1)
        return tuple(out)

    def step(R, j):
        out = [[-c for c in mul_z(a, j)] for a in R]
        for k, a in enumerate(R):
            dest = k + 1 if k < 3 else 1
            for i, c in enumerate(a):
                out[dest][i] += c
        return tuple(tuple(a) for a in out)

    paths = []
    for i in range(1, N, 2):
        mask = 0
        while i:
            mask |= 1 << (i - 1)
            i = -2 * i % N
        paths.append(mask)

    def expansion(j):
        if j % 2:
            return 0
        b = (-j // 2) % (N // 2)
        return j + expansion(b) + expansion(b + N // 2)

    phases = [expansion(j) % N for j in range(1, N)]
    by_rem = {}
    by_sig = {}
    pops = Counter()
    records = []

    def visit(j, mask, t, S, R):
        if j == N:
            v = tuple((mask & p).bit_count() for p in paths)
            sig = (t, v, S % N)
            key = (t, R)
            assert by_rem.setdefault(key, sig) == sig
            assert by_sig.setdefault(sig, R) == R
            pops[key] += 1
            records.append((mask, t, v, S % N, R))
            return
        visit(j + 1, mask, t, S, R)
        visit(j + 1, mask | (1 << (j - 1)), t + 1, S + phases[j - 1], step(R, j))

    visit(1, 0, 0, 0, (one, zero, zero, zero))
    assert len(by_rem) == {8: 128, 16: 32658}[N]
    assert max(pops.values()) == {8: 1, 16: 3}[N]
    print(
        "EXACT",
        "N=",
        N,
        "subsets=",
        len(records),
        "classes=",
        len(by_rem),
        "max_class=",
        max(pops.values()),
    )
    for p in (17, 97, 257, 65537):
        if (p - 1) % N:
            continue
        z = next(
            pow(a, (p - 1) // N, p)
            for a in range(2, p)
            if pow(pow(a, (p - 1) // N, p), m, p) == p - 1
        )
        powers = [pow(z, i, p) for i in range(m)]
        seen = {}
        hits = 0
        witness = None
        for mask, t, v, S, R in records:
            rem = tuple(sum(c * x for c, x in zip(a, powers)) % p for a in R)
            key = (t, rem)
            old = seen.setdefault(key, (mask, v, S, R))
            if old[1] != v:
                hits += 1
                if witness is None:
                    witness = (old, (mask, v, S, R), rem)
        if N == 16:
            assert (len(seen), hits) == ((32370, 288) if p == 17 else (32658, 0))
        print("FINITE", p, "z=", z, "classes=", len(seen), "different_path_hits=", hits)
        if witness:
            a, b, rem = witness
            nodes = lambda mask: [i for i in range(1, N) if mask >> (i - 1) & 1]
            print(
                " WITNESS",
                nodes(a[0]),
                nodes(b[0]),
                "v=",
                a[1],
                b[1],
                "S=",
                a[2],
                b[2],
                "remainder=",
                rem,
            )


def witness():
    N, p, z = 16, 17, 3
    A = [6, 7, 9, 10, 11]
    B = [3, 5, 8, 12, 15]

    def loc(T):
        P = [1]
        for j in T:
            r = pow(z, j, p)
            P = [(a - r * b) % p for a, b in zip([0] + P, P + [0])]
        return P

    def remainder(P):
        P = P[:]
        while len(P) > 4:
            n = len(P) - 1
            a = P.pop()
            P[n - 3] = (P[n - 3] + a) % p
        return P

    LA, LB = loc(A), loc(B)
    assert len(A) == len(B) == 5
    assert remainder(LA) == remainder(LB) == [10, 10, 11, 12]
    print("L_A coefficients low-to-high:", LA)
    print("L_B coefficients low-to-high:", LB)
    print("L_A-L_B:", [(a - b) % p for a, b in zip(LA, LB)])
    print("Both remainders:", remainder(LA))
    print("Difference is 3*(Y^4-Y) over F_17")
    assert [(a - b) % p for a, b in zip(LA, LB)] == [0, 14, 0, 0, 3, 0]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(8)
    run(16)
    witness()
