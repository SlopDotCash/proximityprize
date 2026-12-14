#!/usr/bin/env python3
"""Exact local checks for paley-cubic-covariance.md, with no dependencies."""
import argparse
from itertools import combinations, product


def chi(p, x):
    k = pow(x % p, (p - 1) // 2, p)
    return k if k < 2 else -1


def histogram(p, row, partner, s, t, ratio):
    out = [0] * p
    for b in partner:
        if b in row:
            continue
        if ratio:
            u = (row[0] - b) * pow(row[1] - b, -1, p) % p
            y = u * (s * u + t) ** 2
        else:
            y = (s * b + t) ** 2
            for a in row:
                y *= a - b
        out[y % p] += 1
    out[0] = 0
    return out


def check_histograms(p, row, partner, ratio):
    # Work on a spanning set of differences within each square class.
    labels = range(1, p)
    signs = [chi(p, x) for x in range(p)]
    reps = {signs[x]: x for x in labels}
    basis = [(x, reps[signs[x]]) for x in labels if x != reps[signs[x]]]
    accum = [[0] * len(basis) for _ in basis]
    count = len(partner - set(row))
    signed = 0
    for b in partner:
        y = 1
        for a in row:
            y *= a - b
        signed += chi(p, y)
    for s, t in product(range(p), repeat=2):
        if not s and not t:
            continue
        h = histogram(p, row, partner, s, t, ratio)
        assert max(h) <= (3 if ratio else len(row) + 2)
        assert count - 1 <= sum(h) <= count
        assert abs(sum(h[i] * signs[i] for i in labels) - signed) <= 1
        for r in labels:
            # At output x the original histogram is read at x/r.
            inv = pow(r, -1, p)
            v = [h[a * inv % p] - h[b * inv % p] for a, b in basis]
            for i, u in enumerate(v):
                if u:
                    for j, w in enumerate(v):
                        accum[i][j] += u * w
    for i, (a, b) in enumerate(basis):
        for j, (c, d) in enumerate(basis):
            dot = (a == c) + (b == d) - (a == d) - (b == c)
            assert accum[i][j] == p * (p - 1) * count * dot
    return (p ** 2 - 1) * (p - 1)


def check_moment(p, rows, partner, degree):
    s = sum(sum(chi(p, (a - b) * (a - d)) for a in rows) ** degree
            for b, d in product(partner, repeat=2))
    t = 0
    for row in product(rows, repeat=degree):
        total = 0
        for b in partner:
            y = 1
            for a in row:
                y *= a - b
            total += chi(p, y)
        t += total ** 2
    assert s == t


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    draws = tests = moments = 0
    for p in (5, 7, 11, 13, 17):
        rows = list(range(min(p, 5)))
        for partner in (set(range(p)), set(range(1, p, 2)), {0, 1, p - 1}):
            for degree in (2, 4):
                check_moment(p, rows, partner, degree)
                moments += 1
                for row in combinations(rows, degree):
                    for ratio in ([False, True] if degree == 2 else [False]):
                        draws += check_histograms(p, row, partner, ratio)
                        tests += 1
    print(f'{moments} moment identities, {tests} covariance tests, '
          f'{draws} coefficient choices checked exactly')


if __name__ == '__main__':
    main()
