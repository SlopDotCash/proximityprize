"""Exact separation checks for sixteenth-rate coset lists."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import lru_cache
from math import comb, isqrt

if __package__:
    from .sixteenth_coset_moments import BUDGET
else:
    from sixteenth_coset_moments import BUDGET

T = 66
H = 2**21


def tagged():
    # A ten-subset of the reserve can complete any required exponent sum.
    reserve = (21, 35, 52, 89, 135, 163, 176, 187, 207, 229, 266, 354, 382, 416, 485)
    assert len(set(reserve)) == 15 and all(0 < x < 512 for x in reserve)
    sums = [{0}] + [set() for _ in range(10)]
    for x in reserve:
        for j in range(10, 0, -1):
            sums[j].update((s + x) % 512 for s in sums[j - 1])
    assert len(sums[10]) == 512
    ordinary = 511 - len(reserve)
    count = comb(ordinary, 23)
    assert ordinary < H - 1 and count > 2**130
    cap = sum(comb(501, j) for j in range(23))
    assert cap == 145485860425814927724303511464579577952 < BUDGET
    print(
        "tagged agreements, count, shorter-loss cap",
        34 * H - 24,
        count,
        cap,
    )


# A state F is an internal vertex of a cut, O an absent subtree,
# Z the unique zero-signature cut (both children selected).
# Outputs are (first and second signed coordinates, size paid here,
# left and right incoming states, inclusion/exclusion coefficient).
def transitions(d, a):
    if a == "O":
        return [(0, 0, 0, "O", "O", 1)]
    if d < 2:
        return []
    if a == "Z":
        return [(0, 0, 2, "O", "O", 1)]
    return [
        (0, 0, 2, "O", "O", 1),
        (1, -1, 2, "O", "O", 1),
        (-1, 1, 2, "O", "O", 1),
        (1, 0, 1, "O", "F", 1),
        (0, 1, 1, "O", "F", 1),
        (-1, 0, 1, "F", "O", 1),
        (0, -1, 1, "F", "O", 1),
        (0, 0, 0, "F", "F", 1),
        (0, 0, 0, "Z", "Z", -1),
    ]


@lru_cache(None)
def pairs(d, a, b):
    """Ordered signature pairs by two sizes and total distance up to two."""
    if a == b == "O":
        return {(0, 0, 0): 1}
    r = Counter()
    for x, y, t, l, m, u in transitions(d, a):
        for X, Y, s, L, M, v in transitions(d, b):
            z = abs(x - X) + abs(y - Y)
            if z > 2:
                continue
            for (i, j, k), A in pairs(d - 1, l, L).items():
                if z + k > 2:
                    continue
                for (p, q, h), B in pairs(d - 1, m, M).items():
                    if z + k + h <= 2 and t + i + p <= T and s + j + q <= T:
                        r[t + i + p, s + j + q, z + k + h] += u * v * A * B
    assert all(x >= 0 for x in r.values())
    return +r


@lru_cache(None)
def hidden(d):
    """Canonical signatures by cut size and number of hidden selections."""
    if d < 2:
        return {}
    r = Counter({(2, 0): 2, (2, 1): 1})
    for (i, j), a in hidden(d - 1).items():
        if i + 1 <= T:
            r[i + 1, j] += 4 * a
        for (u, v), b in hidden(d - 1).items():
            if u + i <= T:
                r[u + i, v + j] += a * b
    if d >= 3:
        r[4, 2] -= 1
    return +r


def small(d, p):
    M = 2 ** (d + 1)

    def cuts(x):
        yield (x,)
        yield (M - x,)
        if x % 2 == 0:
            for a in cuts(x // 2):
                for b in cuts(M // 2 - x // 2):
                    yield a + b

    short = {}
    classes = {}
    z = next(z for z in range(2, p) if pow(z, M // 2, p) == p - 1)
    for A in cuts(M // 4):
        if len(A) == 1:
            continue
        v = tuple(int(i in A) - int(i + M // 2 in A) for i in range(M // 2))
        e = sum(A) % (2 * M)
        assert e % 2 == 0
        val = 1
        for i in A:
            val = val * (1 - pow(z, i, p)) % p
        assert classes.setdefault((len(A), e), val) == val
        if v not in short or len(A) < short[v][0]:
            short[v] = (len(A), set())
        if short[v][0] == len(A):
            short[v][1].add(e)
    hist = Counter()
    for v, (t, E) in short.items():
        j = (t - sum(map(abs, v))) // 2
        hist[t, j] += 1
        assert len(E) >= max(1, 2 * j)
    assert hist == hidden(d)
    ctr = Counter()
    for v, (i, _) in short.items():
        for w, (j, _) in short.items():
            dist = sum(abs(x - y) for x, y in zip(v, w))
            if dist <= 2:
                ctr[i, j, dist] += 1
    assert ctr == pairs(d, "F", "F")
    print("exhaustive M, p, projected signatures", M, p, len(short))


def projected():
    h = H
    a = hidden(9)
    m = sum(n for (i, j), n in a.items() if i == T)
    z = sum(n * isqrt(10**8 * max(1, 2 * j)) for (i, j), n in a.items() if i == T)
    q = pairs(9, "F", "F")
    assert q[T, T, 0] == m and not q[T, T, 1]
    b = q[T, T, 0] + q[T, T, 2]
    bound = z * z // (10**8 * b * 1024)
    print("Mcount, weight x 10000, closed pairs, bound", m, z, b, bound)
    print("t, distance", 67 * (h // 2) - 1, 2 * h)
    assert bound == 476231735280795488197907519225571944926 > 2**128


def volume():
    # volume witness via powers-of-two entropy inequality
    n = 2**30
    k = n // 16
    r = 1434000
    assert 16**1024 > 15**1024 * 2**95
    assert (n - k - r) >= 14 * (k + r) and 14**4 > 2**15
    assert 4 * k + 15 * 95 * k // 1024 - 31 + 15 * r // 4 - 256 * r > 160
    assert n - 254 * (n // 8 - k) < 0 and n == 2**30
    # X counts unequal parities on n//2 pairs. E 2^-X <= (9/10)^(n/2).
    assert 2 * 15 * 113 * 5 >= 128**2
    assert 2**9 * 9**64 < 10**64
    assert n // 128 > 2 * 416 + 62 + 160
    assert 4 * n < 2**254 and 32 * (2**94 + 2 * n) < 2**254

    print("volume r at least, min mixed lower threshold", r, n // 16)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tagged()
    for depth in [2, 3, 4]:
        small(depth, 257)
    projected()
    volume()
