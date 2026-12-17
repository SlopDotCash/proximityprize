#!/usr/bin/env python3
"""Lane 18: two-parameter families with coefficients +-1 for the (3,3,3,3) pattern.

Input: output of `s16_l18_dim4_3333_family N all` (per quadruple: its 12 exponents and all
directions v in {0,1,2}^12 of exact one-parameter families through it).
For every pair of directions (v1, v2) it tests whether the base exponents are, modulo n, of the
form  l0 + l1 v1 + l2 v2 + (n/2) eps  (eps in {0,1}^12).  If so, the candidate family

    points  P_i(c, S, U) = c (-1)^{eps_i} S^{v1_i} U^{v2_i}

contains the input quadruple (c = zeta^l0, S = zeta^l1, U = zeta^l2).  The determinant of the
four vectors (1, e1, e2, e3) is then an integer polynomial in S, U (c factors out); it is
expanded exactly with sympy and the family is kept iff it is identically zero.  A kept family is
a characteristic-free identity, like family T in dimension three: it holds in every commutative
ring.  It is reported with the stabiliser of the input orbit (trivial stabiliser = asymmetric
under all maps x -> u x + c).

usage: s16_l18_dim4_3333_uniform.py N FAMFILE REPSFILE
"""
import sys, itertools
import sympy as sp

n = int(sys.argv[1])
S, U, z = sp.symbols('S U z')
stabs = [int(l.split()[1]) for l in open(sys.argv[3]) if l.split()[0] == '15']

def parse(line):
    pts = line.split('points ')[1].split('  directions')[0].replace('|', ' ').replace(',', ' ').split()
    e = [int(x) for x in pts]
    dirs = [d.strip('[]').replace('|', '') for d in line.split('directions ')[1].split()[1:]]
    return e, [[int(ch) for ch in d] for d in dirs]

def det_poly(signs, v1, v2, m=2):
    P = [z ** signs[i] * S ** v1[i] * U ** v2[i] for i in range(12)]
    rows = []
    for r in range(4):
        a, b, c = P[3 * r:3 * r + 3]
        rows.append([1, a + b + c, a * b + a * c + b * c, a * b * c])
    d = sp.expand(sp.Matrix(rows).det(method='berkowitz'))
    return sp.expand(sp.rem(d, z ** (m // 2) + 1, z))

found = {}
lines = open(sys.argv[2]).read().splitlines()
for idx, line in enumerate(lines):
    e, dirs = parse(line)
    hit = None
    zero = [0] * 12
    for m in (2, 4, 8):
        if n % m or hit: continue
        for v1, v2 in itertools.chain(((v, zero) for v in dirs), itertools.combinations(dirs, 2)):
            for l1 in range(n):
                for l2 in (range(n) if any(v2) else [0]):
                    r = [(e[i] - l1 * v1[i] - l2 * v2[i]) % n for i in range(12)]
                    if len({x % (n // m) for x in r}) != 1: continue
                    eps = [((x - r[0]) % n) // (n // m) for x in r]
                    key = (m, tuple(eps), tuple(v1), tuple(v2))
                    if len(set(zip(eps, v1, v2))) < 12: continue      # two points coincide identically
                    if key in found: ok = found[key]
                    else: ok = found[key] = det_poly(eps, v1, v2, m) == 0
                    if ok: hit = key; break
                if hit: break
            if hit: break
    st = stabs[idx] if idx < len(stabs) else '?'
    if hit:
        m, eps, v1, v2 = hit
        pts = [f"w^{eps[i]} S^{v1[i]} U^{v2[i]}" for i in range(12)]
        print(f"orbit {idx} (stabiliser {st}) exponents {e}: uniform family (w a primitive {m}-th root of unity) "
              + " | ".join(", ".join(pts[3 * r:3 * r + 3]) for r in range(4)))
    else:
        print(f"orbit {idx} (stabiliser {st}) exponents {e}: no family with coefficients in mu_8 from these directions")
