"""Rank of the order-3 origin matrix modulo 2^61-1, block by block, versus blockBudget.

Origin substitution (unscaledLocalImage at center 0, received 0, d = 3):
  X -> T,  Y0 -> T (Y1 - T Y2 + T^2 Y3 + E),  Yj -> Yj (visible jets),
truncated to contact order tau + 3 eps < m.  Source X^x Y0^a Y1^b1 Y2^b2 Y3^b3 maps to
  sum_{e+p+q+r=a} a!/(e!p!q!r!) (-1)^q T^(x+a+q+2r) E^e Y1^(p+b1) Y2^(q+b2) Y3^(r+b3).
Rank computed modulo a 61-bit prime (a lower bound for the rank over Q, equal to it unless the
prime divides a minor; it is an upper-bound witness only if equal to the block-min count).
Columns: partition support with b1+2b2+3b3 <= W, total jet degree t <= v, x + D t < L; we take
D large and L = D (v+1) so that x ranges freely up to the block limit (x < m + something).
"""
import sys, itertools
if __name__ == "__main__" and len(sys.argv) > 1:
    sys.exit("usage: exact_block_rank.py")
from math import factorial
from collections import defaultdict
from fo4core import blockBudget

PR = (1 << 61) - 1

def rank_mod(rows, cols, entries):
    # entries: dict (ri, ci) -> value ; gaussian elimination mod PR
    R = len(rows); C = len(cols)
    M = [[0] * C for _ in range(R)]
    for (i, j), val in entries.items():
        M[i][j] = val % PR
    rank = 0
    col = 0
    rowsleft = list(range(R))
    for c in range(C):
        piv = None
        for r in rowsleft:
            if M[r][c]:
                piv = r; break
        if piv is None:
            continue
        rowsleft.remove(piv)
        inv = pow(M[piv][c], PR - 2, PR)
        prow = M[piv]
        for r in rowsleft:
            if M[r][c]:
                f = M[r][c] * inv % PR
                Mr = M[r]
                for cc in range(c, C):
                    if prow[cc]:
                        Mr[cc] = (Mr[cc] - f * prow[cc]) % PR
        rank += 1
    return rank

def exact_rank(m, W, v):
    # group source monomials by block (t, w) where w = sourceWeight = x + 3a + 2b1 + b2 (d=3: X:1, Yj: 3-j)
    total = 0
    blocks_src = defaultdict(list)
    xmax = 3 * v + m + 3 * W + 5
    for t in range(v + 1):
        for b3 in range(t + 1):
            for b2 in range(t + 1 - b3):
                for b1 in range(t + 1 - b3 - b2):
                    if b1 + 2 * b2 + 3 * b3 > W:
                        continue
                    a = t - b1 - b2 - b3
                    for x in range(xmax):
                        w = x + 3 * a + 2 * b1 + b2
                        blocks_src[(t, w)].append((x, a, b1, b2, b3))
    for key, srcs in blocks_src.items():
        cols = srcs
        rowidx = {}
        entries = {}
        for ci, (x, a, b1, b2, b3) in enumerate(cols):
            for e in range(a + 1):
                for p in range(a + 1 - e):
                    for q in range(a + 1 - e - p):
                        r = a - e - p - q
                        tau = x + a + q + 2 * r
                        if tau + 3 * e >= m:
                            continue
                        coef = factorial(a) // (factorial(e) * factorial(p) * factorial(q) * factorial(r))
                        if q % 2:
                            coef = -coef
                        mon = (tau, e, p + b1, q + b2, r + b3)
                        if mon not in rowidx:
                            rowidx[mon] = len(rowidx)
                        entries[(rowidx[mon], ci)] = entries.get((rowidx[mon], ci), 0) + coef
        if not rowidx:
            continue
        total += rank_mod(list(rowidx), cols, entries)
    return total

print("command: python3 exact_block_rank.py")
print("rank_p = rank modulo the prime 2^61-1, block by block; rank_p <= rank over Q <= blockBudget")
for (m, W, v) in [(4, 3, 4), (6, 4, 6), (8, 5, 8), (10, 6, 10)]:
    er = exact_rank(m, W, v)
    bb = blockBudget(3, m, W, v)
    verdict = "rank over Q = blockBudget" if er == bb else f"rank over Q in [{er}, {bb}]"
    print(f"m={m} W={W} v={v}: rank_p {er}  blockBudget {bb}  ({verdict})")
    sys.stdout.flush()
