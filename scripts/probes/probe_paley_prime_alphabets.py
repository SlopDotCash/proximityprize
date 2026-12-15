#!/usr/bin/env python3
"""Exact minimum distances from generator matrices over fields of order 3 and 9."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def field(q):
    # In the nonsplit case write i^2 = 2 and represent a+i*b by a+3b.
    def add(x, y):
        return (x%3+y%3) % 3 + 3*((x//3+y//3) % 3)

    def mul(x, y):
        a, b, c, d = x%3, x//3, y%3, y//3
        return (a*c+2*b*d) % 3 + 3*((a*d+b*c) % 3)

    A = [[add(x, y) for y in range(q)] for x in range(q)]
    M = [[mul(x, y) for y in range(q)] for x in range(q)]
    return A, M


def systematic(p):
    squares = {i*i % p for i in range(1, p)}
    q = 3 if 3 in squares else 9
    add, mul = field(q)
    lam = 1 if q == 3 else 3
    eps = 1 if p % 4 == 1 else -1
    require(mul[lam][lam] == eps*p % 3, ("eigenvalue", p))
    inv = mul[lam].index(1)
    rows = []
    # I + L/lambda + J/p acts as twice the projector onto the desired eigenspace.
    for t in range(p):
        row = []
        for u in range(p):
            v = (t-u) % p
            chi = 0 if not v else 1 if v in squares else 2
            row.append(add[mul[chi][inv]][(pow(p, -1, 3)+int(u == t)) % 3])
        rows.append(row)
    rank = 0
    for i in range(p):
        pivot = next((j for j in range(rank, p) if rows[j][i]), None)
        if pivot is None:
            continue
        require(rank == i, "cyclic information set")
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = mul[rows[rank][i]].index(1)
        row = rows[rank] = [mul[scale][x] for x in rows[rank]]
        for j in range(p):
            if j != rank:
                factor = mul[2][rows[j][i]]
                rows[j] = [add[a][mul[factor][b]] for a, b in zip(rows[j], row)]
        rank += 1
    require(rank == (p+1)//2, ("rank", p, rank))
    return rows[:rank], add, mul


def distance(p):
    rows, add, mul = systematic(p)
    k, q = len(rows), len(add)
    # Enumerate nonzero words up to nonzero scalar, using the first nonzero pivot.
    best = p
    count = 0
    for leading in range(k):
        for rest in product(range(q), repeat=k-leading-1):
            count += 1
            size = 1 + sum(x != 0 for x in rest)
            if size >= best:
                continue
            parity = rows[leading][k:]
            for c, row in zip(rest, rows[leading+1:]):
                if c:
                    parity = [add[a][mul[c][b]] for a, b in zip(parity, row[k:])]
            best = min(best, size+sum(x != 0 for x in parity))
    require(count == (q**k-1)//(q-1), ("coverage", p))
    w = best+1
    require(w*w >= 2*p+2 if q == 3 else 3*w*w+2*w >= 8*(p+1), ("bound", p, best))
    print(f"F{q} p={p} projective words={count} d={best}")


def cyclic_distance(p):
    rows, add, mul = systematic(p)
    k, q = len(rows), len(add)
    for row in rows:
        shifted = [row[-1], *row[:-1]]
        for c, gen in zip(shifted[:k], rows):
            factor = mul[2][c]
            shifted = [add[a][mul[factor][b]] for a, b in zip(shifted, gen)]
        require(not any(shifted), ("cyclicity", p))
    # Every lighter word has a cyclic shift with information weight <= floor(k*(best-1)/p).
    best = p
    count = 0
    for h in range(1, k+1):
        if h*p > k*(best-1):
            break
        for indices in combinations(range(k), h):
            for rest in product(range(1, q), repeat=h-1):
                parity = rows[indices[0]][k:]
                for c, i in zip(rest, indices[1:]):
                    parity = [add[a][mul[c][b]] for a, b in zip(parity, rows[i][k:])]
                best = min(best, h+sum(x != 0 for x in parity))
                count += 1
    w = best+1
    require(w*w >= 2*p+2 if q == 3 else 3*w*w+2*w >= 8*(p+1), ("cyclic bound", p))
    print(f"F{q} p={p} cyclic representatives tested={count} d={best}")


if __name__ == "__main__":
    for length in (5, 7, 11, 13, 23):
        distance(length)
    for length in (17, 19, 23, 37):
        cyclic_distance(length)
