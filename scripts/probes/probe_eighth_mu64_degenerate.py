#!/usr/bin/env python3
"""Check degree-six spline witnesses for every surviving 64-site layout, at both named primes.

The input census and its completeness argument live in p2-mca-eighth-window.md.
The descent from a saturated order-128 configuration is in eighth-planar-progress.md.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations
from json import loads
from pathlib import Path

from probe_mu64_unit_lattice import PRIMES, require

CENSUS = Path(__file__).with_name("p2_mca_eighth")


def rank(rows, p):
    r = 0
    for col in range(len(rows[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        pivot = rows[r][col]
        for i in range(r + 1, len(rows)):
            t = rows[i][col]
            if t:
                rows[i] = [(pivot * a - t * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def check(layout, roots, p):
    # A degree-six scalar spline with f_0 = 0 must have f_i = Z_{0i} g_i.
    # Residual coefficient counts are 1, 1, 5.
    def block(x, i, sign):
        v = sign
        support = layout["0" + i]
        for t in support:
            v = v * (x - roots[t]) % p
        return [v * pow(x, j, p) % p for j in range(7 - len(support))]

    rows = []
    for i, j in combinations("123", 2):
        for exponent in layout[i + j]:
            rows.append([value for l in "123" for value in
                         block(roots[exponent], l, int(l == i) - int(l == j))])
    require(len(rows) == 14 and all(len(r) == 7 for r in rows), "wrong matrix dimensions")
    require(rank(rows, p) == 6, "degree-six kernel is not one dimensional")


def main():
    layouts = []
    for pattern in ("662", "653", "644", "554"):
        result = loads((CENSUS / f"quartets_n64_D7_{pattern}.json").read_text())
        require(result["checked"] == len(result["hits"]), "missing a post-filter layout")
        for hit in result["hits"]:
            sites = hit["E"]
            require(len(set().union(*sites.values())) == 28, "overlapping classes")
            layouts.append(sites)
    require(len(layouts) == 56, "unexpected census size")
    for p, g in zip(PRIMES, (3, 37)):
        z = pow(g, (p - 1) // 64, p)
        require(pow(z, 32, p) == p - 1, "incorrect root order")
        for a in range(1, 64, 2):
            roots = [pow(z, a * i, p) for i in range(64)]
            for layout in layouts:
                check(layout, roots, p)
        print(f"p={p}: all {32 * len(layouts)} reduced matrices have rank 6 of 7")


if __name__ == "__main__":
    main()
