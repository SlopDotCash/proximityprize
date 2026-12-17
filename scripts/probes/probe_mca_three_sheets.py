#!/usr/bin/env python3
"""Finite controls and exact numerical thresholds for mca-three-sheets.md."""

from math import comb, isqrt
from random import Random

from probe_mca_private_subsets import B, P, evaluate, interpolate, vanisher
from probe_mca_weighted_jets import ranks
from probe_mu64_unit_lattice import require

N = 2**30
M = 2**22


def divisors(v):
    return sorted({t for i in range(1, isqrt(v)+1) if v % i == 0 for t in (i, v//i)})


def numerical():
    require(comb(130, 65) < B < comb(131, 65), "minimum variable count")
    require((131-14)*5 > 2*256 and 131*2 > 256, "large index")
    for g, candidates in [(2451, [1, 2, 4]), (2452, [1, 3, 457, 1371, 12239, 36717])]:
        gap = 4*M+g
        miss = 124*M-g
        require([v for v in divisors(gap+1) if v <= M] == candidates, "slack divisors")
        require(7*(miss-34*M) > 2*N, "all-used range")
        require(miss & -miss == (1 if g == 2451 else 4), "all-used index")
    d = 36717
    require(N > 48*d, "pair independence")
    require(1000*(2*4*N+50*2399*d) <= 61*50*4*N, "pair rectangle")
    require(1000*(21*N+511*1020*12239) <= 61*511*N, "smaller triple cube")
    require(21*N//(511*d)+1020 == 2221, "largest triple cube")
    require((4*M+2452)//d+1 == 457, "exceptional gap")
    source = linear = local = 0
    for ell, (cnt, single, _) in enumerate(ranks(3, 96, 72, 162)):
        weight = 1537-ell
        source += weight*cnt
        linear += weight*cnt*(96-ell)
        local += weight*single
    require((source, linear, local) == (2234768003, 104039312, 43843507086), "jet sums")
    require(96*457*source-2221*local == 667312589610, "jet surplus")
    require(1536+162*1536*(10*2221*1536)**4 < 2**119, "jet capacity")
    require(96*N*d**2 < 2**254, "separable Wronskians")
    require(65409*129*64*125 > 65537*2080*488, "interpolation")
    require(65536+128*N+65536*128*(2+2*(2*N+1)*N) < 2**90 < B, "sections")
    print("Arithmetic and index sieve passed")


def basis(p, q, u):
    """Complement P*L + Q*L inside the polynomials of degree below d+u."""
    d = len(p)-1
    pivots = {}

    def add(row):
        row = row+[0]*(d+u-len(row))
        for j, r in enumerate(row):
            if r % P == 0:
                continue
            if j not in pivots:
                pivots[j] = [a*pow(r, -1, P) % P for a in row]
                return True
            row[:] = [(a-r*b) % P for a, b in zip(row, pivots[j])]
        return False

    for f in (p, q):
        for j in range(u):
            require(add([0]*j+f), "independence of two blocks")
    extra = [j for j in range(d+u) if add([0]*j+[1])]
    require(len(extra) == d-u, "complement dimension")
    return extra


def fibers(p, q):
    out = {}
    for x in range(1, P):
        a, b = evaluate(p, x), evaluate(q, x)
        if b:
            out.setdefault(a*pow(b, -1, P) % P, []).append(x)
    return {y: xs for y, xs in out.items() if len(xs) == len(p)-1}


def maps():
    # Include degree drops on the numerator side and changes of both coordinates.
    for d in (2, 3, 4, 6, 8):
        for a, b in ((0, 1), (2, 7)):
            p = [comb(d, i)*pow(-a, d-i, P) % P for i in range(d+1)]
            q = [comb(d, i)*pow(-b, d-i, P) % P for i in range(d+1)]
            yield p, q
            yield [(v-w) % P for v, w in zip(p, q)], q
    # A cubic with nonconstant denominator and no pure power parameter.
    yield [4, 2, 0, 1], [2, 5, 1, 0]


def controls():
    rng = Random(49251)
    cases = expansions = 0
    for p, q in maps():
        d = len(p)-1
        cells = fibers(p, q)
        require(len(cells) >= 5, "enough complete fibers")
        targets = list(cells)[:5]
        sites = sum((cells[y] for y in targets), [])
        free = sorted(set(range(1, P))-set(sites))
        for u in range(1, d+1):
            extra = basis(p, q, u)
            for ell in (1, 2, 4):
                k = (ell-1)*d+u
                coeffs = [[rng.randrange(P) for _ in range(ell-(i >= u))] for i in range(d)]
                values = []
                for y in targets:
                    for x in cells[y]:
                        b = evaluate(q, x)
                        row = [pow(x, i, P)*pow(b, ell-1, P) for i in range(u)]
                        row.extend(pow(x, i, P)*pow(b, ell-2, P) for i in extra)
                        values.append(sum(c*evaluate(f, y) for c, f in zip(row, coeffs)) % P)
                require(not any(interpolate(sites, values)[k:]), "channel degree")
                # Test the two scalar tests on a basis and the first forbidden degree.
                for j in range(ell+1):
                    ys = [pow(y, j, P) for y in targets]
                    shifted = [(a*y) % P for a, y in zip(ys, targets)]
                    agree = not any(interpolate(targets, ys)[ell:])
                    agree_y = not any(interpolate(targets, shifted)[ell:])
                    require(agree == (j < ell), "long component")
                    require((agree and agree_y) == (j < ell-1), "short component")
                # Every amount of padding, using the same numerator after division.
                for t in range(u):
                    padding = free[:t]
                    v = vanisher(padding)
                    scale = [evaluate(v, x)*pow(evaluate(q, x), ell-1, P) % P for x in sites]
                    # Constant term of the long block has degree <ell only on the folded row.
                    good = [pow(y, ell-1, P) for y in targets]
                    bad = [pow(y, ell, P) for y in targets]
                    for fold, data in [(True, good), (False, bad)]:
                        rows = [a*data[i//d] % P for i, a in enumerate(scale)]+[0]*t
                        poly = interpolate(sites+padding, rows)
                        require((not any(poly[k:])) == fold, "lifted witness")
                    expansions += 1
                cases += 1
    print("Rational channel controls", cases, "padding controls", expansions)


if __name__ == "__main__":
    numerical()
    controls()
