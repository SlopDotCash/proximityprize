#!/usr/bin/env python3
"""Exact checks for the two lower bounds on a set carrying many shifted ratios."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from itertools import product

from probe_paley_shift_multiplicities import require


def mul(p, a, b):
    return {x*y % p for x, y in product(a, b)}


def div(p, a, b):
    return a*pow(b, -1, p) % p


def ratios(p, a):
    return {div(p, x, y) for x, y in product(a, repeat=2)}


def spectral(p, u, labels):
    labels = labels | {-x % p for x in labels}
    r = Counter((x-y) % p for x, y in product(u, repeat=2))
    mass = sum(r[z] for z in labels)
    s = len(labels)
    good = {z for z in labels if 2*s*r[z] >= mass}
    require(2*sum(r[z] for z in good) >= mass, "discarded differences")
    triple = Counter(((x-y) % p, (x-z) % p) for x, y, z in product(u, repeat=3))
    e3 = sum(v**3 for v in r.values())
    require(e3 == sum(v*v for v in triple.values()), "third energy")
    trace = sum(triple[d, e]*r[(d-e) % p] for d, e in product(good, repeat=2))
    direct = sum(r[(x-z) % p] for x, y, z in product(u, repeat=3)
                 if (x-y) % p in good and (y-z) % p in good)
    require(trace == direct, "triple trace")
    require(16*s*len(u)**3*trace >= mass**4, "spectral lower bound")
    require(trace**2 <= e3*sum(r[(d-e) % p]**2 for d, e in product(good, repeat=2)),
            "trace upper bound")


def check(p, a, x, t):
    u, r = ratios(p, a), ratios(p, x)
    d = mul(p, u, u) & ratios(p, r)
    ax = mul(p, a, x)
    require(len(ax)*len(d) <= len(mul(p, a, d))*len(mul(p, x, d)), "product sizes")
    aa = mul(p, a, a)
    hits = {v: sum((v*b+t*(1-v)) % p in a for b in a) for v in r-{1}}
    mu = Counter((div(p, v*j, k), j*(1-v) % p) for v in hits for j, k in product(a, repeat=2))
    total = sum(c*sum((s*y+t*z) % p in aa for y in aa) for (s, z), c in mu.items())
    require(total >= len(a)**2*sum(hits.values()), "affine amplification")
    pairs = [(v, w) for v, w in product(hits, repeat=2)
             if div(p, v, w) in d and div(p, 1-v, 1-w) in u]
    require(sum(c*c for c in mu.values()) <= len(a)**2*len(pairs), "collision bound")
    q = Counter()
    points = defaultdict(list)
    for v, w in pairs:
        h = div(p, 1-v, 1-w)
        b = div(p, 1, w)
        c = div(p, v, w)
        require(b in r and c in d and (c-(1-h)*b-h) % p == 0, "rectangular grid")
        q[h] += 1
        points[h].append((b, c))
    lifts = Counter((div(p, (1-h)*j, k), j*h % p)
                    for h in q if h != 1 and q[h] >= 2 for j, k in product(d, r))
    rr, dd = mul(p, r, r), mul(p, d, d)
    triples = set()
    for h, line in points.items():
        if h == 1 or len(line) < 2:
            continue
        for (v, w), (y, z) in product(line, repeat=2):
            if v == y:
                continue
            for k, j in product(r, d):
                first, second = (k*v % p, j*w % p), (k*y % p, j*z % p)
                require(first[0] in rr and first[1] in dd, "enlarged coordinates")
                require(len({k, first[0], second[0]}) == 3, "distinct abscissas")
                require(len({j, first[1], second[1]}) == 3, "distinct ordinates")
                require(((first[0]-k)*(second[1]-j)-(first[1]-j)*(second[0]-k)) % p == 0,
                        "collinearity")
                triples.add(((k, j), first, second))
    require(len(triples) == len(d)*len(r)*sum(v*(v-1) for h, v in q.items() if h != 1),
            "ordered triple injection")
    lifted = 0
    for (s, z), count in lifts.items():
        require(count <= sum((s*y+z) % p in d for y in r), "multiplicity")
        occ = sum((s*y+z) % p in dd for y in rr)
        require(occ >= 2, "two hits on enlarged grid")
        lifted += count*occ**2
    require(lifted >= len(d)*len(r)*sum(v*v for h, v in q.items() if h != 1 and v >= 2),
            "second amplification")
    freq = Counter(div(p, b-t, y) for b, y in product(a, x))
    energy = sum(c*c for c in freq.values())
    require(energy <= len(a)*len(x)+len(x)*sum(hits.values()), "shift energy")
    for threshold in sorted(set(freq.values())):
        labels = {z for z, f in freq.items() if f >= threshold}
        popular = {b for b in a if 2*len(a)*sum(div(p, b-t, y) in labels for y in x)
                   >= sum(freq[z] for z in labels)}
        target = {j*(b-t) % p for j, b in product(a, popular)}
        factors = Counter(z*y % p for z, y in product(labels, ax))
        mass = sum(freq[z] for z in labels)
        require(all(2*len(a)*factors[v] >= mass for v in target), "pivot multiplicity")
        require(len(target)*mass <= 2*len(a)*len(labels)*len(ax), "compressed size")
        spectral(p, aa | {j*t % p for j in a}, target)
    print(f"p={p} shift={t} n={len(a)} common={len(d)} energy={energy} labels={len(freq)}")


if __name__ == "__main__":
    for prime, length in [(17, 4), (31, 5), (53, 6), (101, 9)]:
        first = {pow(3, i, prime) for i in range(length)}
        for base in (3, 2):
            second = {pow(base, i, prime) for i in range(length)}
            for shift in (1, 2, prime-1):
                check(prime, first, second, shift)
