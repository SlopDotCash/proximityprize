#!/usr/bin/env python3
"""Check low Lee weights in the half-rate projective Reed–Solomon code.

The only computation needed in the proofs is the four exceptional primes in
exclude_six. All calculations use integers and no third-party dependencies.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product
from math import isqrt


def columns(p):
    """Rows of the symmetric Paley conference matrix. Index p is infinity."""
    d = (p - 1) // 2
    chi = [0] + [1 if pow(i, d, p) == 1 else -1 for i in range(1, p)]
    rows = [tuple(chi[(t + u) % p] for t in range(p)) + (1,) for u in range(p)]
    rows.append((1,) * p + (0,))
    assert all(sum(a * b for a, b in zip(row, col)) == p * (i == j)
               for i, row in enumerate(rows) for j, col in enumerate(rows))
    return rows


def signed_col(col, s):
    return tuple(s * c for c in col)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def two_rows(C, i, j, a, b):
    """The exact two-row extremizer, recovered from its coefficient vector."""
    p = len(C) - 1
    c = [a * u if a * u == b * v else 0 for u, v in zip(C[i], C[j])]
    assert sum(map(abs, c)) == (p - 1) // 2
    x = tuple(sum(u * v for u, v in zip(row, c)) for row in C)
    assert (x[i], x[j]) == (a * (p - 1) // 2, b * (p - 1) // 2)
    assert max(abs(y) for k, y in enumerate(x) if k not in (i, j)) == 1
    assert sum(map(abs, x)) == 3 * (p - 1) // 2
    return x


def exhaust_thirteen():
    # Sharp 3-transitivity permits fixing three selected sites. A global
    # sign fixes the coefficient of infinity. Enumerate all remaining ternary
    # vectors including the two required nonzero coefficients at 0 and 1.
    C = columns(13)
    endpoints = {two_rows(C, i, j, a, b)
                 for i, j in combinations(range(14), 2)
                 for a, b in product((-1, 1), repeat=2)}
    assert len(endpoints) == 4 * 91
    seen = Counter()
    tries = 0

    def visit(k, h, x):
        nonlocal tries
        if k == 13:
            tries += 1
            if max(x) > 6 or min(x) < -6:
                return
            L = sum(map(abs, x))
            if L <= 18:
                assert L == 18 and (h == 4 or (h == 6 and x in endpoints))
                seen[h] += 1
            return
        if k >= 2:
            visit(k + 1, h, x)
        visit(k + 1, h + 1, add(x, C[k]))
        visit(k + 1, h + 1, add(x, signed_col(C[k], -1)))

    visit(0, 1, C[13])
    assert tries == 4 * 3**11 and set(seen) == {4, 6}
    print(f"p=13, normalized vectors of support >=3: {tries:,}, low words {dict(seen)}")


def exclude_six():
    # For each p enumerate all six selected sites after fixing infinity, 0, 1,
    # with coefficient at infinity +1. On the six exceptional rows equality
    # in the parity bound requires absolute value 1. Test actual weight on
    # all remaining rows. This covers both signs by global negation.
    for p in (29, 37, 53, 61):
        d = (p - 1) // 2
        C = columns(p)
        tries = survived = 0
        for a, b, c in combinations(range(2, p), 3):
            S = (0, 1, a, b, c)
            rows = [tuple(C[u][(-v) % p] for u in S) for v in S]
            for w in product((-1, 1), repeat=5):
                tries += 1
                if abs(sum(w)) != 1:
                    continue
                if any(abs(1 + row[0] * w[0] + row[1] * w[1] + row[2] * w[2]
                           + row[3] * w[3] + row[4] * w[4]) != 1 for row in rows):
                    continue
                survived += 1
                x = [1 + sum(C[u][t] * s for u, s in zip(S, w)) for t in range(p)]
                assert sum(map(abs, x)) + 1 > 3 * d
        assert tries == 32 * (p - 2) * (p - 3) * (p - 4) // 6
        print(f"p={p}, six-site tests {tries:,}, passed six parity equalities {survived:,}")


def check_traces():
    total = 0
    for p in range(13, 128, 2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        C = columns(p)
        values = set()
        for lam in range(2, p):
            # Count the affine points plus infinity independently.
            points = 1
            for t in range(p):
                z = t * (t - 1) * (t - lam) % p
                points += 1 if z == 0 else 2 * (pow(z, (p - 1) // 2, p) == 1)
            trace = p + 1 - points
            values.add(trace)
            for w in product((-1, 1), repeat=4):
                x = C[p]
                for u, s in zip((0, p - 1, p - lam), w[1:]):
                    x = add(x, signed_col(C[u], s * w[0]))
                assert 2 * sum(map(abs, x)) == 3 * p + 3 + trace * w[0] * w[1] * w[2] * w[3]
                total += 1
        bound = isqrt(4 * p)
        assert values == {t for t in range(-bound, bound + 1) if (p + 1 - t) % 4 == 0}
    print(f"Signed Legendre trace tests: {total:,}")


def check_corrections():
    # Include the two missing columns, both center signs, and infinity.
    total = 0
    for p in (13, 17, 19, 31, 41):
        d = (p - 1) // 2
        C = columns(p)
        for i, j in ((p, 0), (1, 3)):
            for b in (-1, 1):
                x = two_rows(C, i, j, 1, b)
                for h in (1, 2):
                    for S in combinations(range(p + 1), h):
                        for w in product((-1, 1), repeat=h):
                            y = x
                            for u, s in zip(S, w):
                                y = add(y, signed_col(C[u], s))
                            if max(map(abs, y)) > d:
                                continue
                            total += 1
                            assert sum(map(abs, y)) >= 2 * p - 11
    print(f"Centered one/two-column corrections: {total:,}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled for this verifier")
    exclude_six()
    check_traces()
    check_corrections()
    exhaust_thirteen()
