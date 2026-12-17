#!/usr/bin/env python3
"""Signature rank of the real cyclotomic units of Q(zeta_n)^+, n = 2^nu.

Units: eta_t = zeta^{-t/2}(1 - zeta^t)/ (something) made real: for odd t, the real number
   r_t = 2 sin(pi t / n)   ( = |1 - zeta^t| up to sign, = -i zeta^{-t/2}(1 - zeta^t) with zeta^{1/2} = zeta_{2n} )
Under the embedding sigma_v (v odd), r_t -> 2 sin(pi v t / n).  The quotients r_t / r_1 are units of
Q(zeta_n)^+ (cyclotomic units).  Sign matrix: S[v][t] = sign(sin(pi v t/n)) * sign(sin(pi v/n)).
Rank over F_2 of the (n/4 embeddings) x (n/4 - 1 units r_t/r_1, t = 3,5,..,n/2-1) matrix, together
with -1, gives the signature rank of the cyclotomic unit group (out of n/4).
"""
import math, sys

def f2_rank(rows):
    rows = [int("".join(map(str, r)), 2) for r in rows]
    rank = 0
    width = max((r.bit_length() for r in rows), default=0)
    for bit in reversed(range(width)):
        piv = next((i for i in range(rank, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> bit & 1:
                rows[i] ^= rows[rank]
        rank += 1
    return rank

for nu in range(4, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
    n = 1 << nu
    vs = list(range(1, n // 2, 2))          # embeddings of Q(zeta_n)^+ (v mod +-)
    ts = list(range(3, n // 2, 2))          # units r_t / r_1
    cols = []
    # unit -1
    cols.append([1 for v in vs])
    for t in ts:
        cols.append([0 if math.sin(math.pi * v * t / n) * math.sin(math.pi * v / n) > 0 else 1 for v in vs])
    # rank of the sign vectors (as rows = units)
    print(f"n={n}: degree of Q(zeta_n)^+ = {len(vs)}, signature rank of <-1, r_t/r_1> = {f2_rank(cols)}")
