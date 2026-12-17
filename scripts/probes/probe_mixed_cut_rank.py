#!/usr/bin/env python3
"""Replay the mixed rank bounds at combined dimension 134. See mixed-cut-rank.md."""

import argparse
from collections import deque
from math import comb, prod
from pathlib import Path
import re

BUDGET = 154095187621958656428822154526901524485
LEAN = (Path(__file__).resolve().parents[2] /
        "ArkLib/Research/ProximityGap/Frontier/MixedCutRank.lean")
# Name, pencil increments, additional seeds, applicable message dimensions.
PROFILES = (
    ("full45", 8, 14, [(4, 5, 20)], 55, 79),
    ("full54", 8, 14, [(5, 4, 20)], 55, 79),
    ("fullMiddle", 8, 14, [(5, 3, 15), (3, 5, 15), (4, 4, 16)], 55, 79),
    ("wideMiddle", 11, 14, [(3, 5, 15), (5, 3, 15)], 55, 79),
    ("wide54", 11, 14, [(5, 4, 19)], 55, 79),
    ("early45", 8, 18, [(4, 5, 19)], 55, 64),
    ("late45", 9, 18, [(4, 5, 19)], 65, 79),
)


def require(ok, context):
    if not ok:
        raise ValueError(context)


def closure(n, m, p, q, seeds):
    """Least simultaneous floor on the given rectangle, without padding it."""
    rank = [[i + j - 1 for j in range(m + 1)] for i in range(n + 1)]
    for i in range(2, n + 1):
        rank[i][2] = i + min(i, q)
    for j in range(2, m + 1):
        rank[2][j] = j + min(j, p)
    for i, j, value in seeds:
        require(1 <= i <= n and 1 <= j <= m and 0 <= value <= i * j, (i, j, value))
        rank[i][j] = max(rank[i][j], value)
    todo = deque((i, j) for i in range(2, n + 1) for j in range(2, m + 1))
    while todo:
        i, j = todo.popleft()
        new = max(rank[i - 1][j], rank[i][j - 1]) + 1
        if i < n:
            new = max(new, (rank[i - 1][j] + rank[i + 1][j] + 1) // 2)
        if j < m:
            new = max(new, (rank[i][j - 1] + rank[i][j + 1] + 1) // 2)
        if new > rank[i][j]:
            require(new <= i * j, (i, j, new))
            rank[i][j] = new
            for u, v in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if 2 <= u <= n and 2 <= v <= m:
                    todo.append((u, v))
    return rank


def contraction(rank, p):
    """Track every retained degree. Derive the scalar recurrence independently."""
    m = len(rank[0]) - 1
    total = [0] + [sum(range(j, 0, -p)) for j in range(1, m + 1)]
    row = [None] + [list(range(j, 0, -p)) for j in range(1, m + 1)]
    for j in range(1, m + 1):
        require(rank[2][j] == j + min(j, p), ("pencil", j))
    for i in range(3, len(rank)):
        for j in range(2, m + 1):
            degrees = [j, i * j - rank[i][j]]
            degrees.extend((row[j][a] if a < len(row[j]) else 0)
                           + (row[j - 1][a - 1] if a <= len(row[j - 1]) else 0)
                           for a in range(2, j))
            row[j] = degrees
            total[j] += total[j - 1] - rank[i][j] + rank[i - 1][j] + 1
            require(sum(degrees) == total[j], ("contraction", i, j))
    return total[m]


def differences(rank):
    positive, negative = [], []
    for i in range(2, len(rank)):
        for j in range(2, len(rank[0])):
            delta = (rank[i][j] + rank[i - 1][j - 1]
                     - rank[i - 1][j] - rank[i][j - 1])
            require(abs(delta) <= 1, (i, j, delta))
            if delta:
                (positive if delta > 0 else negative).append((i, j))
    return positive, negative


def paths(r, p, positive, negative):
    def weight(points):
        return sum(comb(136 - i - j, r + 1 - i) for i, j in points)

    correction = sum(comb(133 - t, r - 1) for t in range(p, 135 - r, p))
    return comb(134, r) + weight(negative) - weight(positive) + correction - comb(134 - p, r)


def certificate(source, name):
    """Read the signed supports from the Lean source, preserving multiplicities."""
    block = source.split(f"def {name} : Profile :=", 1)[1].split("⟩", 1)[0]
    p, pos, neg = re.fullmatch(r"\s*⟨(\d+),\s*\[([^]]*)\],\s*\[([^]]*)\]", block).groups()

    def entries(text):
        return [(int(i), int(j)) for i, j in re.findall(r"\((\d+),\s*(\d+)\)", text)]

    return int(p), entries(pos), entries(neg)


def kernel(rows, width, field):
    """Right kernel by exact row reduction over a prime field."""
    a = [[x % field for x in row] for row in rows]
    pivot = {}
    for j in range(width):
        i = len(pivot)
        k = next((h for h in range(i, len(a)) if a[h][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        scale = pow(a[i][j], -1, field)
        a[i] = [x * scale % field for x in a[i]]
        for h, row in enumerate(a):
            if h != i and row[j]:
                a[h] = [(x - row[j] * y) % field for x, y in zip(row, a[i])]
        pivot[j] = i
    return [[-a[pivot[j]][k] % field if j in pivot else int(k == j)
             for j in range(width)] for k in range(width) if k not in pivot]


def control(nodal):
    """Dimension-five cuts at distinct sites in F_65537, dividing off their vanishers."""
    field = 65537

    def shorten(size, excess, start):
        degree = excess + 4
        roots = range(start, start + size - 5)
        if nodal:
            def value(x, j):
                return prod(x - z for z in roots) * pow(x, j, field) % field

            pairs = [(2 * i, 2 * i + 1) for i in range(excess)]
            rows = [[value(a, j) - value(b, j) for j in range(degree + 1)] for a, b in pairs]
        else:
            g = [1]
            for z in roots:
                g = [(x - z * y) % field for x, y in zip([0] + g, g + [0])]
            rows = [[g[h - j] if h >= j else 0 for j in range(degree + 1)]
                    for h in range(1, excess + 1)]
        basis = kernel(rows, degree + 1, field)
        require(len(basis) == 5, "shortening")
        return basis

    u, v = shorten(67, 8, 100), shorten(68, 16, 200)
    rows = [[0] * 25 for _ in range(len(u[0]) + len(v[0]) - 1)]
    for i, f in enumerate(u):
        for j, g in enumerate(v):
            for a, x in enumerate(f):
                for b, y in enumerate(g):
                    rows[a + b][5 * i + j] += x * y
    return 25 - len(kernel(rows, 25, field))


def run():
    source = LEAN.read_text(encoding="utf-8")
    for r in range(55, 80):
        s = 134 - r
        # The first shift test at t=3 forces k>=8 on the late branch.
        require(comb(140 + (7 if r >= 65 else 6), s) <= BUDGET * comb(s + 3, 3), r)
    controls = (("seed22", 8, 12, [], 55, 79), ("seed23", 8, 12, [], 55, 79))
    for name, p, q, extra, lo, hi in controls + PROFILES:
        seed = {"seed22": 22, "seed23": 23}.get(name, 21)
        cert = certificate(source, name) if extra else None
        costs = {}
        for r in range(lo, hi + 1):
            rank = closure(r, 135 - r, p, q, [(5, 5, seed), *extra])
            pos, neg = differences(rank)
            if cert is not None:
                require(cert == (p, pos, neg), ("Lean support", name, r))
            costs[r] = contraction(rank, p)
            require(costs[r] == paths(r, p, pos, neg), ("paths", name, r))
        peak = max(costs.values())
        require((peak > BUDGET) == (name == "seed22"), (name, peak))
        print(name, peak, [r for r, value in costs.items() if value == peak])
    print("finite controls (cusp, nodes)", control(False), control(True))


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    run()
