#!/usr/bin/env python3
"""Degree-2 split pencils (three disjoint full fibres) on mu_N.

A degree-2 map phi with fibres {a1,a2},{b1,b2},{c1,c2} exists iff the three monic
quadratics X^2 - s X + p are linearly dependent, i.e. the points (s,p) are collinear.
Toric (deck transformation x -> -x or x -> c/x) iff all s = 0 or all p equal.

Characteristic 0: exact in Z[zeta_N].  Characteristic p: arithmetic mod p.
Usage: python3 tpc_deg2.py N [p ...]
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 2):
    _sys.exit("usage: tpc_deg2.py N [P...]")

import itertools
import sys

sys.path.insert(0, __import__('os').path.dirname(__file__))
from tpc_cyclo import Cyc, valid_field


def char0(N):
    C = Cyc(N)
    pairs = list(itertools.combinations(range(N), 2))
    sp = {}
    for (i, j) in pairs:
        s = C.add(C.root(i), C.root(j))
        p = C.root(i + j)
        sp[(i, j)] = (s, p)
    res = {"toric": 0, "nontoric": 0}
    examples = []
    for t in itertools.combinations(pairs, 3):
        if len(set(t[0]) | set(t[1]) | set(t[2])) < 6:
            continue
        M = [[C.one(), sp[q][0], sp[q][1]] for q in t]
        if C.is_zero(C.det3(M)):
            ss = [sp[q][0] for q in t]
            ps = [sp[q][1] for q in t]
            toric = all(C.is_zero(s) for s in ss) or (ps[0] == ps[1] == ps[2])
            key = "toric" if toric else "nontoric"
            res[key] += 1
            if not toric and len(examples) < 5:
                examples.append(t)
    return res, examples


def charp(N, p):
    assert (p - 1) % N == 0
    # find element of order N
    for g in range(2, p):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            break
    dom = [pow(z, i, p) for i in range(N)]
    pairs = list(itertools.combinations(range(N), 2))
    sp = {(i, j): ((dom[i] + dom[j]) % p, dom[i] * dom[j] % p) for (i, j) in pairs}
    res = {"toric": 0, "nontoric": 0}
    examples = []
    for t in itertools.combinations(pairs, 3):
        if len(set(t[0]) | set(t[1]) | set(t[2])) < 6:
            continue
        (s1, p1), (s2, p2), (s3, p3) = (sp[q] for q in t)
        det = (s2 * p3 - s3 * p2) - (s1 * p3 - s3 * p1) + (s1 * p2 - s2 * p1)
        if det % p == 0:
            toric = (s1 == s2 == s3 == 0) or (p1 == p2 == p3)
            key = "toric" if toric else "nontoric"
            res[key] += 1
            if not toric and len(examples) < 5:
                examples.append(t)
    return res, examples


if __name__ == "__main__":
    try:
        N = int(sys.argv[1])
        ps = [int(x) for x in sys.argv[2:]]
    except ValueError:
        sys.exit("usage: tpc_deg2.py N [P...]")
    if (N < 2 or N & (N - 1) or len(set(ps)) != len(ps)
            or any(not valid_field(N, p) for p in ps)):
        sys.exit("usage: tpc_deg2.py N [P...]")
    r, ex = char0(N)
    print(f"N={N} char 0: {r}; nontoric examples (exponent pairs): {ex}")
    for p in ps:
        r, ex = charp(N, p)
        print(f"N={N} p={p}: {r}; nontoric examples: {ex}")
