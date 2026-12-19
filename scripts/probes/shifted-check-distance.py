#!/usr/bin/env python3
"""Exact dual site-check controls and optional full 16-site lift census."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

from probe_shifted_pair_rank import check

# One realized support in each of the three profiles.
EXAMPLES = [
    (17, 3, 62, 3296, 25154, 39428),
    (17, 3, 62, 7298, 11012, 49480),
    (17, 3, 62, 19202, 37058, 42512),
]


def extend(p, pivots, rows):
    """Return a fresh echelon basis without mutating the input."""
    out = pivots.copy()
    for row in rows:
        for j, v in out.items():
            if row[j]:
                row = [(a-row[j]*b) % p for a, b in zip(row, v)]
        i = next((j for j, a in enumerate(row) if a % p), None)
        if i is not None:
            inv = pow(row[i], -1, p)
            out[i] = [a*inv % p for a in row]
    return out


def kernel(p, rows, n):
    basis = extend(p, {}, rows)
    for i in range(n):
        if i in basis:
            continue
        v = [int(i == j) for j in range(n)]
        for j, row in reversed(list(basis.items())):
            v[j] = -sum(a*b for a, b in zip(v, row)) % p
        yield v


def data(p, g, masks):
    """Return the local dual columns from degree-zero and degree-one syzygies."""
    check(pow(g, 8, p) == p-1, "order")
    xs = [pow(g, i, p) for i in range(1, 16)]
    good = [[i for i, mask in enumerate(masks) if not (mask >> j & 1)] for j in range(1, 16)]
    sets = [set(x for x, core in zip(xs, good) if i not in core) for i in range(4)]
    check(all(len(E) == 5 for E in sets), "error count")
    values = [[prod(x-y for y in E) % p for E in sets] for x in xs]
    a, = kernel(p, values, 4)
    linear = [row+[x*c % p for c in row] for x, row in zip(xs, values)]
    syz = list(kernel(p, linear, 8))
    check(len(syz) == 3, "linear syzygies")
    b = next(v for v in syz if len(extend(p, {}, [a, v[4:]])) == 2)
    columns = []
    for x, core, row in zip(xs, good, values):
        w = pow(prod(x-y for y in xs if y != x), -1, p)
        u = [w*f*c % p for f, c in zip(row, a)]
        v = [w*f*(c+x*d) % p for f, c, d in zip(row, b, b[4:])]
        check(not sum(u) % p and not sum(v) % p, "dual relation")
        col = list(zip(u, v))
        check(len(extend(p, {}, col)) == min(2, len(core)-1), "local rank")
        columns.append(col)
    return xs, good, sets, columns


def rank_checks(p, g, *masks):
    xs, good, _, columns = data(p, g, masks)
    checks = []
    double_rows = {}
    for x, core, col in zip(xs, good, columns):
        vals = [pow(x, j, p) for j in range(7)]
        rows = []
        for j in core[1:]:
            row = [0]*21
            row[7*(j-1):7*j] = vals
            if core[0]:
                row[7*(core[0]-1):7*core[0]] = [-a % p for a in vals]
            rows.append(row)
        checks.append(rows)
        if len(core) == 2:
            double_rows[x] = col[core[0]]
    # At h=4 the two coefficient spaces before shortening have dimensions 3 and 2.
    def visit(i, pivots, private, common, missing):
        if i == len(xs):
            u, v = max(0, 3-private-common), max(0, 2-private-common)
            small = []
            for x in missing:
                a, b = double_rows[x]
                small.append([a*x**j % p for j in range(u)]+[b*x**j % p for j in range(v)])
            answer = -4+2*private+3*common+len(missing)+u+v-len(extend(p, {}, small))
            check(answer == 21-len(pivots), (i, private, common, missing, answer))
            return 1
        kept = visit(i+1, extend(p, pivots, checks[i]), private, common, missing)
        k = len(good[i])
        return kept+visit(i+1, pivots, private+(k == 3), common+(k == 4),
                          missing+[xs[i]] if k == 2 else missing)
    count = visit(0, {}, 0, 0, [])
    print("double sites", len(double_rows), "raw deletion ranks", count)


def obstruction(p, g, *masks):
    xs, good, sets, cols = data(p, g, masks)
    # Normalize one head to zero and the other three to 1 at a private site.
    base = next(i for i in range(4) if all(sets[i] & E for E in sets))
    y = min(sets[base].difference(*(E for i, E in enumerate(sets) if i != base)))
    m = p*p
    lift = {x: pow(x, p, m) for x in xs}
    roots = [set(xs) - sets[base] - E for E in sets]

    def evaluate(i, x):
        if i == base:
            return 0
        check(len(roots[i]) == 6, "saturated head")
        return prod(lift[x]-lift[z] for z in roots[i]) % m

    units = [0 if i == base else pow(evaluate(i, y), -1, m) for i in range(4)]
    moments = [0]*5
    for x, core, col in zip(xs, good, cols):
        vals = [units[i]*evaluate(i, x) % m for i in range(4)]
        for i in core:
            residual = vals[i]-vals[core[0]]
            check(residual % p == 0, "not a realized support")
            a, b = col[i]
            for j, c in enumerate((a, a*x, a*x*x, b, b*x)):
                moments[j] += c*(residual//p)
    a, b, c, d, e = (v % p for v in moments)
    if not (a or b or c or d or e):
        return 0

    def allowed(i, u, v):
        if len(good[i]) >= 3:
            return True
        if len(good[i]) == 1:
            return not (u % p or v % p)
        alpha, beta = cols[i][good[i][0]]
        return (alpha*v-beta*u) % p == 0

    for i, x in enumerate(xs):
        if (b-a*x) % p == (c-b*x) % p == (e-d*x) % p == 0 and allowed(i, a, d):
            return 1
    for i, j in combinations(range(15), 2):
        x, y = xs[i], xs[j]
        if (c-b*(x+y)+a*x*y) % p == 0:
            if allowed(i, b-a*y, e-d*y) and allowed(j, b-a*x, e-d*x):
                return 2
    return 3


def independent_distance(p, g, *masks):
    """Direct raw matrix elimination without the local dual parameterization."""
    m = p*p
    blocks, rows = [], []
    for i in range(1, 16):
        core = [j for j, mask in enumerate(masks) if not (mask >> i & 1)]
        vals = [pow(g, p*i*j, m) for j in range(7)]
        block = []
        for j in core[1:]:
            row = [0]*21
            row[7*(j-1):7*j] = vals
            if core[0]:
                row[7*(core[0]-1):7*core[0]] = [-a % m for a in vals]
            block.append(len(rows))
            rows.append(row)
        if block:
            blocks.append(block)
    check(len(rows) == 25, "syndrome length")
    coeffs, = kernel(p, rows, 21)
    residuals = [sum(x*y for x, y in zip(row, coeffs)) for row in rows]
    check(all(a % p == 0 for a in residuals), "raw lift")
    dual = list(kernel(p, zip(*rows), len(rows)))
    check(len(dual) == 5, "dual dimension")
    syndrome = [sum(a*(b//p) for a, b in zip(r, residuals)) % p for r in dual]
    if not any(syndrome):
        return 0
    columns = list(zip(*dual))
    for k in (1, 2):
        for choice in combinations(blocks, k):
            space = extend(p, {}, [columns[j] for block in choice for j in block])
            if len(extend(p, space, [syndrome])) == len(space):
                return k
    return 3


def census(path, slow):
    counts = Counter()
    seen = set()
    for line in Path(path).read_text().splitlines():
        if line.startswith("S "):
            p, g, *masks = map(int, line.split()[1:])
            key = p, tuple(sorted(masks))
            check(key not in seen, "duplicate")
            seen.add(key)
            doubles = sum(sum(m >> j & 1 for m in masks) == 2 for j in range(1, 16))
            d = obstruction(p, g, *masks)
            if slow:
                check(d == independent_distance(p, g, *masks), key)
            counts[p, doubles, d] += 1
    for k, v in sorted(counts.items()):
        print("prime, doubles, obstruction support", k, "count", v)
    check(counts == {(17, 3, 1): 34, (17, 3, 2): 1334, (17, 5, 1): 6,
                     (17, 5, 2): 3302, (17, 5, 3): 61, (17, 6, 1): 8,
                     (17, 6, 2): 8024, (17, 6, 3): 248,
                     (97, 5, 2): 2, (337, 5, 3): 4}, "lift census")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("log", type=Path, nargs="?", help="shifted-pair-sieve --supports output")
    parser.add_argument("--cross-check", action="store_true", help="also solve raw lift matrices")
    args = parser.parse_args()
    if args.cross_check and args.log is None:
        parser.error("--cross-check requires a supports log")
    for fixture in EXAMPLES:
        rank_checks(*fixture)
        d = obstruction(*fixture)
        check(d == independent_distance(*fixture) == 2, "fixture lift")
        print("minimum lifting defect", d)
    if args.log:
        census(args.log, args.cross_check)
