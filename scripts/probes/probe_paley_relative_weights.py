#!/usr/bin/env python3
"""Check the two relative-map distributions and the smoothed second family."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def relative(p, law):
    out = Counter()
    for (a, x), w in law.items():
        inv = pow(a, -1, p)
        for (b, y), v in law.items():
            out[b*inv % p, (y-x)*inv % p] += w*v
    return out


def slopes(law):
    result = Counter()
    for (a, _), w in law.items():
        result[a] += w
    return result


def overlap(p, law, F):
    return sum(w*sum(f*F[(a*u+x) % p] for u, f in F.items()) for (a, x), w in law.items())


def returns(p, s, v):
    law = Counter({(a, (x+a*a) % p): 1 for a in range(1, s+1) for x in range(v)})
    F = Counter({u: (u*u+2) % 7 for u in range(p)})
    for _ in range(2):
        out = relative(p, law)
        total = sum(law.values())
        slope = slopes(out)
        require(sum(slope.values()) == total*total, ("mass", p, s, v))
        require(s*max(slope.values()) <= total*total, ("slopes", p, s, v))
        require(all(v*w <= slope[a] for (a, _), w in out.items()), ("conditional", p, s, v))
        common = Counter()
        for (a, t), w in law.items():
            for x, f in F.items():
                common[(a*x+t) % p] += w*f
        squared = sum(f*f for f in common.values())
        require(squared == overlap(p, out, F), ("relative maps", p, s, v))
        require(overlap(p, law, F)**2 <= squared*sum(f*f for f in F.values()), "Cauchy")
        law = out


def translated(p, X, B):
    def counts(A, c):
        return Counter((x-c*y) % p for x, y in product(A, repeat=2))

    Y = {(x+y-z) % p for x, y, z in product(X, repeat=3)}
    Z = {(x+y) % p for x, y in product(X, Y)}
    F = Counter((b-z) % p for b, z in product(B, Z))
    for c in range(1, p):
        rx, ry, rb = counts(X, c), counts(Y, c), counts(B, c)
        require(all(ry[t] >= max(rx.values()) for t in rx), ("richness", p, c))
        witnesses = sum(v*rb[t] for t, v in ry.items())
        for t in rx:
            actual = sum(f*F[(c*u-t) % p] for u, f in F.items())
            require(witnesses <= actual, ("smoothing", p, c, t))


def cutoffs():
    for i, j in product(range(1, 101), repeat=2):
        x, y = Fraction(i, 200), Fraction(j, 200)
        if x <= Fraction(1, 4):
            gap = 12*x+13*y-Fraction(31, 4)
            t = Fraction(18, 19)*(Fraction(1, 4)-x+y/2)
            local = Fraction(1, 4)-y+2*t/3
            require(local == -gap/19, "first exponent")
        else:
            gap = 19*x+13*y-Fraction(19, 2)
            t = Fraction(9, 13)*(Fraction(1, 2)-x)
            local = Fraction(1, 4)-(x+y)/2+t/3
            require(local == -gap/26, "second exponent")
        require(local == Fraction(1, 2)-x-y/2-7*t/18, "global exponent")
        if gap >= 0:
            require(0 <= t <= min(3*y/4, Fraction(1, 2)-x), ("range", x, y))


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        for count, length in product(range(1, prime), range(1, 4)):
            returns(prime, count, length)
        partners = list(combinations(range(prime), 3))
        for partner in partners:
            translated(prime, {0, 1}, partner)
        print(f"p={prime} distributions={3*(prime-1)} partners={len(partners)}")
    cutoffs()
    print("cutoffs=10000")
