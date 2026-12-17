#!/usr/bin/env python3
"""Lane 19 audit: independent recheck of pp26-small.md (commit 0fcc1e3647).

Claims audited, for the dimension-four RS code on mu_32:
  (U) no five distinct cubics have >= 12 agreements each with one word
      (characteristic zero, transferred to p > 2^104 by the note's norm bound);
  (L) five explicit cubics have >= 11 agreements each with one word.

Independent of probe_pp26_small.py (no shared code, no Galois reduction).
(U) follows the note's written reduction, which lane 19 re-derived by hand:
some head is 0 after subtraction, the others are c*F_T with T a 3-subset of
exponents, there is a disjoint full triangle (0, F_A, cB*F_B), every further
head is a full neighbour of A or B, and sum_x M_x >= 60 is necessary.
The search is done in a reference prime field; equalities valid in
characteristic zero survive reduction, so the reference search is a superset.
Only rotation (X -> cX) is used to normalise A.

(L) is checked directly in each listed prime field, including the note's
sponsor prime with its stated root.

Usage: python3 s16_l19_five_cubics_mu32.py [reference primes ...]
"""
import sys
from itertools import combinations
from collections import Counter

N = 32
SETS = list(combinations(range(N), 3))
INDEX = {s: i for i, s in enumerate(SETS)}
SPONSOR_P = (2**65 + 94) * 2**65 + 1
SPONSOR_Z = 514396923735585674686581568049091160487


def root32(p):
    for g in range(2, p):
        z = pow(g, (p - 1) // 32, p)
        if pow(z, 16, p) == p - 1:
            return z
    raise ValueError(p)


def tables(p, z):
    xs = [pow(z, j, p) for j in range(N)]
    val = []
    for s in SETS:
        row = []
        for x in xs:
            w = 1
            for a in s:
                w = w * (x - xs[a]) % p
            row.append(w)
        val.append(row)
    return xs, val


def neighbours(p, val, ia):
    """All (T, c) with F_A - c F_T having three roots on the domain, T != A."""
    A = set(SETS[ia])
    fa = val[ia]
    out = []
    for it, T in enumerate(SETS):
        if it == ia:
            continue
        h = len(A.intersection(T))
        ft = val[it]
        cnt = Counter()
        for x in range(N):
            if x in A or x in T:
                continue
            cnt[fa[x] * pow(ft[x], -1, p) % p] += 1
        for c, m in cnt.items():
            if m == 3 - h:
                out.append((it, c))
            assert m <= 3 - h
    return out


def score(heads):
    total = 0
    for x in range(N):
        total += max(Counter(h[x] for h in heads).values())
    return total


def upper(p):
    z = root32(p)
    xs, val = tables(p, z)
    zero = tuple([0] * N)
    reps = [i for i, s in enumerate(SETS)
            if s == min(tuple(sorted((a + r) % N for a in s)) for r in range(N))]
    cache = {}

    def nb(i):
        if i not in cache:
            cache[i] = neighbours(p, val, i)
        return cache[i]

    def vec(it, c):
        return tuple(c * y % p for y in val[it])

    triangles = retained = pairs = 0
    best = 0
    for ia in reps:
        A = set(SETS[ia])
        ha = vec(ia, 1)
        for ib, cb in nb(ia):
            if A.intersection(SETS[ib]):
                continue
            triangles += 1
            hb = vec(ib, cb)
            cand = {}
            for it, c in nb(ia):
                cand[it, c] = vec(it, c)
            for it, c in nb(ib):
                cand[it, c * cb % p] = vec(it, c * cb % p)
            keep = []
            for (it, c), hv in cand.items():
                if it in (ia, ib):
                    continue
                if score((zero, ha, hb, hv)) >= 48:
                    keep.append((it, hv))
            retained += len(keep)
            for i in range(len(keep)):
                for j in range(i + 1, len(keep)):
                    if keep[i][0] == keep[j][0]:
                        continue
                    pairs += 1
                    sc = score((zero, ha, hb, keep[i][1], keep[j][1]))
                    best = max(best, sc)
    print(f"UPPER p={p}: rotation reps={len(reps)} disjoint full triangles={triangles} "
          f"retained fourth heads={retained} pairs scored={pairs} best score={best} "
          f"{'OK (<60)' if best < 60 else 'VIOLATION'}", flush=True)
    return best


def lower(p, z):
    xs = [pow(z, j, p) for j in range(N)]

    def F(s, x):
        w = 1
        for a in s:
            w = w * (x - xs[a]) % p
        return w

    A, B, C, D = (0, 1, 16), (3, 17, 31), (4, 17, 20), (12, 17, 28)

    def scaled(T, anchor):
        c = F(A, xs[anchor]) * pow(F(T, xs[anchor]), -1, p) % p
        return [c * F(T, x) % p for x in xs]

    heads = [[0] * N, [F(A, x) for x in xs], scaled(B, 9), scaled(C, 7), scaled(D, 15)]
    assert len({tuple(h) for h in heads}) == 5
    # best single received word: plurality value per site is not needed here;
    # take the note's supports and check consistency and exact agreement counts.
    rows = [
        (0, 1, 3, 4, 12, 16, 17, 20, 28, 30, 31),
        (0, 1, 7, 9, 15, 16, 23, 25, 26, 27, 29),
        (3, 5, 9, 17, 19, 21, 22, 24, 25, 29, 31),
        (4, 5, 7, 9, 11, 13, 14, 15, 17, 18, 20),
        (2, 6, 8, 10, 12, 15, 17, 21, 23, 25, 28),
    ]
    word = {}
    for h, row in zip(heads, rows):
        for j in row:
            assert word.setdefault(j, h[j]) == h[j], ("inconsistent", j)
    assert len(word) == N
    agree = [sum(h[j] == word[j] for j in range(N)) for h in heads]
    print(f"LOWER p={p}: agreements={agree} {'OK' if min(agree) >= 11 else 'FAIL'}",
          flush=True)


if __name__ == "__main__":
    refs = [int(a) for a in sys.argv[1:]] or [65537, 786433]
    for q in (97, 193, 65537, 786433):
        lower(q, root32(q))
    assert pow(SPONSOR_Z, 16, SPONSOR_P) == SPONSOR_P - 1
    lower(SPONSOR_P, SPONSOR_Z)
    for q in refs:
        upper(q)
