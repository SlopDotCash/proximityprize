#!/usr/bin/env python3
"""Equal-product statistics of the in-tree pencil class census (lane 15).

usage: eqcheck.py CENSUS.jsonl[.gz] ...
For every census row (one class of pencils on mu_n in F_p) report, by prime, how many classes
have the three fibre products equal (phi(0) = phi(infinity): the degenerate member of the pencil
passes through both torus-fixed points), next to the chance rate n^-2.
"""
import gzip
import json
import sys
from collections import defaultdict


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return
    for path in argv[1:]:
        op = gzip.open if path.endswith('.gz') else open
        rows = [json.loads(l) for l in op(path, 'rt') if l.strip()]
        by = defaultdict(lambda: [0, 0, 0])
        for r in rows:
            n = r['n']
            eq = len({sum(S) % n for S in r['T']}) == 1
            key = (r['n'], r['d'], r['p'])
            by[key][0] += 1
            by[key][1] += eq
            by[key][2] += eq and (r['e0'] > 1 or r['einf'] > 1)
        for key in sorted(by):
            c = by[key]
            print("(n, d, p) = %s: %d classes, %d with equal products (chance rate %.2f classes), "
                  "%d of those ramified at 0 or infinity"
                  % (key, c[0], c[1], c[0] / key[0] ** 2, c[2]))


if __name__ == "__main__":
    main(sys.argv)
