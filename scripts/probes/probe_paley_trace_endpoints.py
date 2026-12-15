#!/usr/bin/env python3
"""Check the signed projective trace, exceptional parameters and even powers."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, isqrt, perm, prod
from random import Random

from probe_paley_shift_multiplicities import require


def check_expansion(p, trace):
    # U_j(trace/(2 sqrt(p))) scaled by p^(j/2).
    u = [1, trace]
    for _ in range(63):
        u.append(trace * u[-1] - p * u[-2])
    for r in (1, 2, 3, 7, 16, 32):
        b = [comb(2*r, r-j) - (comb(2*r, r-j-1) if j < r else 0)
             for j in range(r+1)]
        require(min(b) >= 0 and b[0]*(r+1) == comb(2*r, r), "constant coefficient")
        require(sum(c*(2*j+1) for j, c in enumerate(b)) == 4**r, "dimension")
        require(sum(c*u[2*j]*p**(r-j) for j, c in enumerate(b)) == trace**(2*r),
                "symmetric power expansion")


def check_field(p, rng):
    squares = {x*x % p for x in range(1, p)}

    def chi(x):
        return 0 if x % p == 0 else 1 if x % p in squares else -1

    traces = {l: sum(chi(t*(t-1)*(t-l)) for t in range(p)) for l in range(2, p)}
    for trace in traces.values():
        require(trace**2 <= 4*p, "Hasse")
        check_expansion(p, trace)
    m = min(isqrt(p), 8)
    cases = [tuple(range(m)), tuple(sorted(rng.sample(range(p), m)))]
    counts = Counter()
    for a_set in cases:
        q = {s: sum(chi(prod(t-a for a in s)) for t in range(p))
             for s in combinations(a_set, 4)}
        for d in a_set:
            r = Counter()
            total = 0
            for a, b, c in permutations((a for a in a_set if a != d), 3):
                x, y, z = (pow(t-d, -1, p) for t in (a, b, c))
                l = (z-x) * pow(y-x, -1, p) % p
                sign = chi((d-a)*(d-b)*(d-c)*(y-x)**3)
                value = q[tuple(sorted((a, b, c, d)))] + 1
                require(value == sign*traces[l], "signed normalization")
                total += abs(value)
                r[l] += 1
                counts["orientations"] += 1
            e, mass = sum(v*v for v in r.values()), perm(m-1, 3)
            require(sum(r.values()) == mass, "population")
            cap = isqrt(4*p)
            for cut in range(cap):
                exc = [l for l in traces if abs(traces[l]) > cut]
                if 4*len(exc)*e <= mass**2:
                    require(2*sum(r[l] for l in exc) <= mass, "exceptional mass")
                    require(2*total <= (cap+cut)*mass, "trace deficit")
                    counts["cuts"] += 1
                    counts["nonempty"] += bool(exc)
        for w in product((-1, 1), repeat=m):
            f = [sum(s*chi(a-t) for a, s in zip(a_set, w, strict=True)) for t in range(p)]
            bound = 24*sum(abs(v+1)+1 for v in q.values()) + 12*m**3 + 3*p*m*m
            require(sum(v**4 for v in f) <= bound, "repeated roots")
            counts["signings"] += 1
    return counts


def main():
    rng = Random(20261212)
    counts = Counter()
    for p in (17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 67, 71, 79, 83, 101, 127, 149):
        counts.update(check_field(p, rng))
    require(counts["nonempty"] > 0, "exercise a nonempty exception")
    print(dict(counts))


if __name__ == "__main__":
    main()
