#!/usr/bin/env python3
"""Exact arithmetic and BLS tests for list-palette-planes.md.

With --full, also build and replay both finite projection tables.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P >> 128
N = comb(254, 31)
LINE = [
    (1, 32003, 18, 1371), (2, 32004, 18, 447), (4, 32004, 18, 453),
    (8, 32004, 18, 478), (16, 32004, 19, 468), (32, 32004, 18, 105),
    (64, 32005, 18, 7), (128, 31878, 40, 0),
]
PLANE = [
    (1, 32004, 208, 1114), (2, 32005, 194, 1394), (4, 32005, 196, 1464),
    (8, 32005, 193, 1404), (16, 32005, 194, 1426), (32, 32005, 188, 1476),
    (64, 32005, 192, 1276),
]


def require(cond):
    if not cond:
        raise ArithmeticError("palette test failed")


def replay():
    with TemporaryDirectory() as tmp:
        for name, table in [("lines", LINE), ("planes", PLANE)]:
            src = Path(__file__).with_name(f"probe_list_palette_{name}.cpp")
            path = Path(tmp) / name
            run(["c++", "-O3", "-std=c++17", str(src), "-o", str(path)], check=True)
            rows = run([str(path)], check=True, text=True, capture_output=True).stdout
            require([tuple(map(int, line.split())) for line in rows.splitlines()] == table)
            print(name, "verified")


def sizes():
    require(2**254 < P < 2**255)
    # At most eight representatives for the exterior site. A cleared
    # relation with k terms uses at most 2*k chords per term.
    for k, bits, bound in [(3, 23, 121), (4, 25, 166), (4, 34, 202)]:
        cost = (128*(bits + 2*k + 2)) // 508
        failures = 8*comb(comb(254, 2), k)*(2**(bits+1)+1)**k*cost
        require(failures < 2**bound)
        print(f"{k} terms, coefficient at most 2^{bits}, exceptional primes < 2^{bound}")
    require(2*2**22 <= 2**23 and 6*2**22 <= 2**25)
    require(221*12 + 120 + 4*2 + 2*5 + 28 + 16 + 66 + 528 == 3428)
    require(221*46 + 2*528 == 11222 and 11222+2*(528-46) == 12186)
    require((33*221 + 2*(32+33))//2 == 3711)
    for e, t, top in [(3428, 4, 331), (11222, 11, 913), (12186, 12, 985), (3711, 4, 351)]:
        fraction = Fraction(2*t*(t+1)*N, (2112*t-e)*B)
        require(1000*fraction < top)
        print("incidences", e, "list / B <", top, "/ 1000")


def small_remainder(x, height):
    # Euclid maintains a basis (a,-c),(b,d), up to reflecting
    # the second coordinates. At the first b <= height use the
    # opposite signs and the unimodular basis test in the text.
    a, b, c, d = 2**64, x, 0, 1
    while b > height:
        k, r = divmod(a, b)
        a, b, c, d = b, r, d, c+k*d
    return d <= height


def bls():
    z = pow(7, (P-1)//256, P)
    require(pow(z, 128, P) == P-1)
    t = [0] + [pow(1-pow(z, i, P), -1, P) for i in range(1, 256)]
    hits = set()
    count = 0
    for i in range(1, 254):
        den = {k: pow(t[k]-t[i], -1, P) for k in range(i+2, 256)}
        for j in range(i+1, 255):
            for k in range(j+1, 256):
                count += 1
                ratio = (t[j]-t[i])*den[k] % P
                if small_remainder((ratio << 64)//P, 2**22):
                    hits.add((i, j, k))
    inverse = {tuple(sorted((i, 128, 256-i))) for i in range(1, 128)}
    double = {tuple(sorted((i, 128+i, 2*i))) for i in range(1, 128)}
    require(count == comb(255, 3) and hits == inverse | double and len(hits) == 253)
    require(max(Counter(pair for h in hits for pair in combinations(h, 2)).values()) == 1)
    require(max(Counter(i for h in double for i in h).values()) == 2)
    print("BLS", len(hits), "possible triples among", count)


def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in matrix[1:]])
               for i, x in enumerate(matrix[0])) % 257


def crowded_line():
    # Exact products of the two ratios, clearing a common denominator 4.
    def numerator(i):
        half = 128//(i & -i)
        return [(k*i+1, 1) for k in range(half)] + [(k*i+i, -1) for k in range(half)]

    def vector(i, j):
        row = [0]*128
        for x, a in numerator(i):
            for y, b in numerator(j):
                row[(x+y) % 128] += a*b*(-1)**((x+y)//128)
        return row

    pairs = [(2, 126), (2, 128), (2, 130), (3, 4), (4, 128), (4, 255), (65, 193),
             (126, 129), (128, 130), (129, 130), (129, 255), (130, 254), (130, 255)]
    rows = [vector(*pair) for pair in pairs]
    rows += [[4*int(i == 1) for i in range(128)]]
    pivots = []
    for row in rows:
        for j, b in pivots:
            row = [x*b[j]-y*row[j] for x, y in zip(row, b)]
        if any(row):
            pivots.append((next(i for i, x in enumerate(row) if x), row))
    require(len(pivots) == 2)
    print("thirteen nonmatching pairs and the product value have rational rank two")


def cube():
    marks = {1, 11, 13}
    sites = {3, 4, 5, 6, 7, 8, 10}
    support = {a*x % 256 for a in marks for x in sites | {2}}
    require(len(support) == 24 and not support & (marks | {0}))
    require(pow(3, 128, 257) == 256)

    def r(k, x):
        return (pow(3, k, 257)-pow(3, k*x, 257))*pow(1-pow(3, k*x, 257), -1, 257) % 257

    points = [[r(k, i)*r(k, 2) % 257 for k in (1, 3, 5, 7)] for i in sites]
    require(all(det(pts) for pts in combinations(points, 4)))
    print("subset-sum example covers all three marks at every colour")


if __name__ == "__main__":
    sizes()
    crowded_line()
    cube()
    bls()
    if "--full" in argv:
        replay()
