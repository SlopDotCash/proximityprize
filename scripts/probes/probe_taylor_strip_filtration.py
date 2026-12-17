#!/usr/bin/env python3
"""Exact falsification tests for the field-uniform Lean strip-kernel theorem.

Finite-field ranks below are checks, not substitutes for the Lean proof.
Requires python-flint. The --production option checks every cubic-parent block.
"""

import argparse
from collections import defaultdict
from math import comb
from random import Random
from flint import nmod_mat


def entry(c, a, b, v, e):
    return (
        (-1) ** (v - b) * comb(c, e) * comb(c - e, v - b) if e <= c and 0 <= v - b <= c - e else 0
    )


def rank(rows, columns, p):
    if not rows or not columns:
        return 0
    return nmod_mat([[entry(*x, *y) % p for x in columns] for y in rows], p).rank()


def check(columns, t, m, p):
    if not columns:
        return 0, 0, 0
    weights = [a + 2 * b for c, a, b in columns]
    lo, W = min(weights), max(weights)
    s = max(m - 2 * (W - lo), 0)
    # Stronger layer-specific triangular test, allowing arbitrary support holes.
    by_b = defaultdict(list)
    for c, a, b in columns:
        by_b[b].append(c)
    first = next(
        (b for b in sorted(by_b) if b + 2 * (max(by_b[b]) - min(by_b[b])) >= m), max(by_b) + 1
    )
    assert first >= min(s, max(by_b) + 1)
    rows = [(v, e) for e in range(t + 1) for v in range(t - e + 1) if v + 2 * e < m]
    remaining = [x for x in columns if x[2] >= first]
    r = rank(rows, columns, p)
    rr = rank(rows, remaining, p)
    removed = len(columns) - len(remaining)
    assert r == rr + removed, (t, m, p, columns, first, r, rr)
    return r, removed, len(columns)


def multiply(a, b):
    out = defaultdict(int)
    for x, c in a.items():
        for y, d in b.items():
            out[tuple(u + v for u, v in zip(x, y))] += c * d
    return {e: c for e, c in out.items() if c}


def power(a, n):
    out = {(0, 0, 0): 1}
    for _ in range(n):
        out = multiply(out, a)
    return out


def sharpness():
    q = {(1, 1, 0): 1, (1, 0, 1): 1, (0, 2, 0): -1}
    cubic = {(2, 0, 1): 1, (1, 2, 0): 1, (0, 3, 0): -1}
    total = 0
    for parent in (q, cubic):
        for d in range(6):
            for i in range(4):
                poly = multiply(power(parent, d), {(0, 0, i): 1})
                t = sum(next(iter(poly)))
                image = {
                    (v, e): sum(c * entry(*x, v, e) for x, c in poly.items())
                    for e in range(t + 1)
                    for v in range(t - e + 1)
                }
                for p in (2, 3, 5, 101):
                    support = [x for x, c in poly.items() if c % p]
                    weights = [a + 2 * b for c, a, b in support]
                    assert max(weights) - min(weights) == d
                    assert min(b for c, a, b in support) == i
                    assert min(v + 2 * e for (v, e), c in image.items() if c % p) == i + 2 * d
                    total += 1
    return total


def small():
    total = 0
    cs = [(2 - a - b, a, b) for b in range(3) for a in range(3 - b)]
    for mask in range(1 << len(cs)):
        columns = [x for j, x in enumerate(cs) if mask >> j & 1]
        for m in range(7):
            for p in (2, 3, 5, 101):
                check(columns, 2, m, p)
                total += 1
    rng = Random(8009)
    for _ in range(1000):
        t = rng.randrange(16)
        lo = rng.randrange(2 * t + 1)
        W = rng.randrange(lo, 2 * t + 1)
        cols = [
            (t - a - b, a, b)
            for b in range(t + 1)
            for a in range(t - b + 1)
            if lo <= a + 2 * b <= W and rng.randrange(4)
        ]
        m = rng.randrange(2 * t + 3)
        for p in (2, 3, 5, 101):
            check(cols, t, m, p)
            total += 1
    print("exact kernel tests", total, "sharp boundary tests", sharpness(), flush=True)


def production():
    from probe_cubic_parent_mca import PROFILES
    from probe_quadratic_taylor_parent import source

    for d in PROFILES:
        cases = columns = removed = full = rank_sum = 0
        for t in range(d["cs"][0] + 1):
            for z in range(d["m"] + d["W"]):
                lo = max(d["W"] - z, 0)
                outlo = max(d["W"] - z - t, 0)
                hi = max(d["W"] + d["m"] - z - t, 0)
                cs = sorted(source(t, lo, d["W"], d["fs"]))
                # Omitted lower rows are identically zero, so full truncation applies.
                assert all(b >= outlo for c, a, b in cs)
                r, s, n = check(cs, t, hi, 2305843009213693951)
                cases += 1
                columns += n
                removed += s
                full += int(s == n and n > 0)
                rank_sum += r
        assert rank_sum == d["rank"], (d["rate"], rank_sum, d["rank"])
        print(
            "rate",
            d["rate"],
            "blocks",
            cases,
            "rank",
            rank_sum,
            "columns",
            columns,
            "forced independent",
            removed,
            "full-column blocks",
            full,
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--production", action="store_true")
    args = parser.parse_args()
    small()
    if args.production:
        production()
