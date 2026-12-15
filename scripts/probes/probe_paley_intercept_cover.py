#!/usr/bin/env python3
"""Check single-slope covers, incidence translations and the exponent boundary."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def difference(U, V, c, p):
    return Counter((a - c * b) % p for a, b in product(U, V))


def trial(p, P, B, c):
    X = {(x + y - z) % p for x, y, z in product(P, repeat=3)}
    counts = difference(X, X, c, p)
    Q = set(counts)
    inv = pow(c, -1, p)
    opposite = {(-inv * t) % p for t in Q}
    require(opposite == set(difference(X, X, inv, p)), ("reverse", p, c))
    size = len(Q) * max(counts.values())
    require(len(X)**2 <= size <= len(difference(X, X, -1, p))**2, ("size", p, c))

    edges = {(x, y) for x, y in product(B, repeat=2) if (x - c * y) % p in Q}
    translates = [{(x + t) % p for x in shape} for shape in (Q, opposite) for t in range(p)]
    left, charged, squares = set(B), 0, 0
    while left:
        piece = max((left & T for T in translates), key=len)
        require(bool(piece), ("empty", p))
        local = sum(x in left and y in left and (x in piece or y in piece) for x, y in edges)
        require(local <= 2 * len(piece)**2, ("piece", p, c, B))
        squares += len(piece)**2
        charged += local
        left -= piece
    require(charged == len(edges) <= 2 * squares, ("charge", p, c, B))

    U = set(difference(P, B, 1, p))
    top = max(difference(P, B, 1, p).values())
    rp, rb = difference(P, P, c, p), difference(B, B, c, p)
    hits = {v for v in U if c * v % p in U}
    require(sum(rp[t] * rb[t] for t in rp) <= top**2 * len(hits), ("overlap", p, c))
    W = set(difference(U, Q, -1, p))
    lines = difference(Q, Q, c, p)
    rich = difference(W, W, c, p)
    require(len(lines) * max(lines.values()) >= len(Q)**2, ("lines", p, c))
    require(all(rich[t] >= len(hits) for t in lines), ("richness", p, c))
    return charged


def boundary():
    a, b = F(1, 4), F(4, 11)
    require(16 * a + 11 * b == 8 and 10 * a + 11 * b == F(13, 2), "vertex")
    require(a + b == F(27, 44) and 27 * F(8, 27) == 8, "threshold")
    # Exponents in units of log_p(p^(1/308)) at the product vertex.
    m, n, scale, q, slopes, intercepts = 77, 112, 18, 3, 36, 76
    j = n + q - intercepts
    f = 2 * m + n - 308
    e = max(m + n - 154, n - 77)
    require(slopes == 2 * scale and 3 * slopes + 2 * intercepts == 2 * n + 12 * q, "energy")
    require(f == -j - q == 4 * q - 3 * scale, "mass")
    require(6 * e == 3 * scale + 4 * j == -5 * f, "balance")


def main():
    boundary()
    cases = edges = 0
    for p, P in ((5, {0, 1}), (7, {1, 2}), (11, {1, 3}), (23, {0, 1, 6, 7})):
        sizes = range(1, p + 1) if p < 11 else (2, 3)
        for k in sizes:
            for B in combinations(range(p), k):
                for c in range(1, p):
                    edges += trial(p, P, B, c)
                    cases += 1
    print(f"Checked {cases} covers with {edges} directed edges and the exponent boundary.")


if __name__ == "__main__":
    main()
