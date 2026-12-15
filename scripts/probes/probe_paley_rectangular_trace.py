#!/usr/bin/env python3
"""Check weighted traces and the use of distinct slopes on small prime fields."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import product

from probe_paley_ratio_compression import div, mul, ratios
from probe_paley_shift_multiplicities import require


def diff(p, a):
    return Counter((x-y) % p for x, y in product(a, repeat=2))


def check(p, a, x, t):
    u, r = ratios(p, a), ratios(p, x)
    d = mul(p, u, u) & ratios(p, r)
    b, c = mul(p, a, d), {t*j % p for j in d}
    v = mul(p, d, x)
    w = mul(p, x, v)
    rb, rc = diff(p, b), diff(p, c)
    count = Counter(div(p, i-t, j) for i, j in product(a, x))
    triple = Counter(((i-j) % p, (i-k) % p) for i in b for j, k in product(c, repeat=2))
    require(sum(e**2 for e in triple.values()) == sum(rb[z]*rc[z]**2 for z in rb),
            "mixed triple identity")
    q = sum(k*(k-1) for k in triple.values())
    require(q == sum(rb[z]*rc[z]**2 for z in rb if z), "off-diagonal translation")
    rab = diff(p, mul(p, a, b))
    for z, i in product(range(1, p), a):
        for power in (1, 2):
            before = sum(rb[div(p, z, j)]**power for j in x)
            after = sum(rab[div(p, i*z, j)]**power for j in x)
            require(before <= after, "dilated level")
    slopes = {div(p, j, i): (i, j) for i, j in product(a, x)}
    require(len(slopes)*len(d) >= len(a)*len(x), "slope count")
    for level in sorted(set(count.values())):
        labels = {z for z, n in count.items() if n >= level}
        # Leave the denominators |V| and |W| out of the two functions.
        f = Counter(i*j % p for i, j in product(labels, v))
        g = Counter(i*j % p for i, j in product(labels, w))
        require(sum(f.values()) == len(labels)*len(v) and max(f.values()) <= len(v),
                "normalized mass")
        require(all(f[z] <= g[z*j % p] for z, j in product(f, x)), "dilation")
        h = sum(f[(i-j) % p] for i, j in product(b, c))
        require(h >= len(d)*sum(count[z] for z in labels), "mass transfer")
        trans = Counter()
        for i, j, k in product(b, c, b):
            trans[i, (k-j) % p] += f[(i-j) % p]
        mixed = sum(f[z]*n for (_, z), n in trans.items())
        require(mixed == sum(sum(f[(i-j) % p] for i in b)**2 for j in c), "column identity")
        trace = sum(n**2 for n in trans.values())
        require(h**4 <= len(b)*len(c)**2*len(labels)*len(v)**2*trace, "lower trace")
        require(trace == sum(f[i]*f[j]*k*rb[(i-j) % p] for (i, j), k in triple.items()),
                "expansion")
        energy = sum(f[i]*f[j]*rb[(i-j) % p]**2 for i, j in product(f, repeat=2))
        require(trace**2 <= sum(k*k for k in triple.values())*len(v)**2*energy, "upper trace")
        diag = sum(f[i]**2*k*rb[0] for (i, j), k in triple.items() if i == j)
        first = sum(f[i]*f[j]*rb[(i-j) % p] for i, j in product(f, repeat=2) if i != j)
        second = energy-sum(k*k*rb[0]**2 for k in f.values())
        require(max(0, trace-diag-first)**2 <= len(v)**2*second*q, "factorial trace")
        for slope, (i, j) in slopes.items():
            codes = set()
            for y, z in product(f, repeat=2):
                pt, val, intercept = i*(y-z) % p, j*y % p, j*z % p
                require((pt*slope+intercept-val) % p == 0, "incidence")
                codes.add((pt, val, intercept))
            require(len(codes) == len(f)**2, "recovery at a fixed slope")
    return len(set(count.values()))


if __name__ == "__main__":
    total = 0
    for prime, n in [(13, 3), (17, 4), (31, 5), (41, 5)]:
        for base, shift in product((2, 3), (1, 2, prime-1)):
            first = {pow(3, i, prime) for i in range(n)}
            second = {pow(base, i, prime) for i in range(n)}
            total += check(prime, first, second, shift)
    print("verified", total, "weighted level sets")
