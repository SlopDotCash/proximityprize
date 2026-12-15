#!/usr/bin/env python3
"""Exact projective pair transform, complementary Gram matrix, and modular ranks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb

from probe_paley_parity_check import forms
from probe_paley_shift_multiplicities import require


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, x in enumerate(v):
            if not x % p:
                continue
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = [(inv*y) % p for y in v]
                break
            u = pivots[i]
            for j in range(i+1, len(v)):
                v[j] = (v[j]-x*u[j]) % p
    return len(pivots)


def check(p):
    V = range(p+1)
    E = list(combinations(V, 2))
    h = len(E)
    W = [[int(x in edge) for edge in E] for x in V]
    C = [[0]*(p+1) for _ in V]
    for x in V:
        for y in V:
            det = (1 if x == p else -1 if y == p else x-y) if x != y else 0
            s = pow(det, (p-1)//2, p)
            C[x][y] = -1 if s == p-1 else s
    e = C[0][1]
    P = [[C[a][c]*C[a][d]*C[b][c]*C[b][d] for c, d in E] for a, b in E]
    T = [[C[a][b]*C[c][d]*(C[a][c]*C[b][d]+e*C[a][d]*C[b][c])
          for c, d in E] for a, b in E]
    split, B = {}, []
    for s in forms(p, 2):
        roots = tuple(x for x in V if s[x] == 0)
        row = [s[a]*s[b] for a, b in E]
        if not roots:
            B.append(row)
        elif len(roots) == 2:
            split[roots] = row
    require(len(B) == p*(p-1)//2 and [split[I] for I in E] == P, ("factorization", p))
    require(all(P[i][j] == P[j][i] for i in range(h) for j in range(h)), ("symmetry", p))
    columns = list(zip(*(P+B)))
    for i, (a, b) in enumerate(E):
        for j in range(i, h):
            c, d = E[j]
            common = (a in E[j])+(b in E[j])
            gram = sum(x*y for x, y in zip(columns[i], columns[j]))
            require(gram == p*p*(i == j)-(p+1)*common+3, ("Gram", p, i, j, gram))
            require(T[i][j] == T[j][i], ("matching", p, i, j))
            if common:
                require(T[i][j] == 1, ("overlap", p, i, j))
            else:
                # Check the cycle normalization by enumerating the three cycles.
                cycles = sum(C[x][y]*C[y][z]*C[z][t]*C[t][x] for x, y, z, t in
                             ((a, b, c, d), (a, b, d, c), (a, c, b, d)))
                require(cycles == P[i][j]+T[i][j], ("cycles", p, i, j))
                singular = ((3-2*cycles) % 3 == 0)
                require(4*singular == 1+e*cycles, ("minor", p, i, j))
    require(rank(P, p) == h, ("split rank", p))
    require(rank(B, p) == len(B) and rank(B+W, p) == h, ("joint rank", p))
    cuts = 0
    if p <= 13:
        # Order the complement classes by requiring infinity outside the set.
        seen = set()
        nonsplit = [s for s in forms(p, 2) if 0 not in s]
        for size in range(2, p):
            for A in combinations(range(p), size):
                key = tuple(sum(s[x] for x in A)**2 for s in nonsplit)
                require(key not in seen, ("cut", p, A))
                seen.add(key)
        cuts = len(seen)
        require(cuts == 2**p-p-2, ("cuts", p, cuts))
    print(f"p={p} pair rank={h} nonsplit rank={len(B)} entries={comb(h+1,2)} cuts={cuts}")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11, 13, 17, 19, 23):
        check(prime)
