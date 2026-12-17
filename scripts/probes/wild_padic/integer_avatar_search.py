#!/usr/bin/env python3
"""Search for split pencils over Q whose sites are +-g^e (integer avatar).

usage: zsearch.py g E d   (sites +-g^e for 0 <= e < E, three disjoint d-subsets)
Prints triples with collinear locators, normalised to contain exponent 0.
"""
import sys, itertools
from math import gcd
from fractions import Fraction
from collections import defaultdict


def esym(vs):
    c = [1]
    for v in vs:
        c = [(c[i] if i < len(c) else 0) + (c[i - 1] * v if i > 0 else 0) for i in range(len(c) + 1)]
    return tuple(c[1:])


def norm(v):
    h = 0
    for x in v:
        h = gcd(h, abs(x))
    if h == 0:
        return None
    v = tuple(x // h for x in v)
    for x in v:
        if x < 0:
            return tuple(-y for y in v)
        if x > 0:
            return v


def main():
    g = int(sys.argv[1]); E = int(sys.argv[2]); d = int(sys.argv[3])
    sites = [(s, e) for e in range(E) for s in (1, -1)]
    val = {x: x[0] * g ** x[1] for x in sites}
    subs = [(frozenset(S), esym([val[x] for x in S])) for S in itertools.combinations(sites, d)]
    lines = defaultdict(set)
    N = len(subs)
    for i in range(N):
        A, a = subs[i]
        for j in range(i + 1, N):
            B, b = subs[j]
            if A & B:
                continue
            dv = norm(tuple(y - x for x, y in zip(a, b)))
            if dv is None:
                continue
            k = next(t for t, x in enumerate(dv) if x)
            t = Fraction(a[k], dv[k])
            pt = tuple(Fraction(x) - t * y for x, y in zip(a, dv))
            lines[(dv, pt)].add(i); lines[(dv, pt)].add(j)
    found = 0
    for key, idx in lines.items():
        if len(idx) < 3:
            continue
        for tri in itertools.combinations(sorted(idx), 3):
            A, B, C = (subs[t][0] for t in tri)
            if A & B or A & C or B & C:
                continue
            if min(e for S in (A, B, C) for _, e in S) != 0:
                continue
            sets = [sorted(val[x] for x in S) for S in (A, B, C)]
            prods = set()
            for S in sets:
                p = 1
                for v in S:
                    p *= v
                prods.add(p)
            sym = all(sorted(-v for v in S) == S for S in sets)
            tag = ("EQPROD" if len(prods) == 1 else "") + (" SYM" if sym else "")
            G = 1000003
            vecs = [esym([x[0] * G ** x[1] for x in sorted(S)]) for S in (A, B, C)]
            u = [y - x for x, y in zip(vecs[0], vecs[1])]
            v = [y - x for x, y in zip(vecs[0], vecs[2])]
            ident = all(u[i] * v[j] == u[j] * v[i] for i in range(d) for j in range(i))
            tag += " IDENTITY" if ident else " ACCIDENT"
            found += 1
            print(sorted(sets), tag)
    print("total", found)


if __name__ == "__main__":
    if len(sys.argv) != 4 or sys.argv[1] in ("-h", "--help"):
        print(__doc__); sys.exit(0)
    main()
