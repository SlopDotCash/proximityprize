#!/usr/bin/env python3
"""Check overlapping-grid constants and enumerate the ordered line counts."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from itertools import permutations

from probe_paley_grid_partition import ETA, H, exp_lower, require


def estimates():
    d = 2**16+1
    rho = F(H-d, H)
    require(2*F(".88")**2*rho > 1, "injective projection")
    require(1-rho*F(".88")**2 < F(".23") and 14*F(".27")**2 > 1, "stabilizer")
    for mean, threshold in [(".97", ".885"), (".88", ".599")]:
        require((rho*F(mean))**4-F(2, H) > F(threshold), "correlation")
    require(exp_lower(F(".7")) > 2, "logarithm")
    charge = F(1, 2)+F(6, H)+4*(F(31, 1800)+F(".07")-F(29, 1800)+F(3, 60))
    require(charge*120 < F("118.2"), "integrated incidence")
    x = (114*F(".885")+107*F(".599")-120)/221
    val = 114*(F(".885")-x)**2+107*(F(".599")-x)**2+240*x
    require(val > F("118.2"), "two spectral ranges")
    print("upper cost", charge*120, "lower cost", val)
    require(195**2*ETA+F(2*d, H) < F(".03"), "transfer to full grid")
    for j, s, target in [(2, H//128, ".983"), (3, H//128, ".98"), (195, H//4, ".52")]:
        e = d + 2*j*j*ETA*H
        require(e < s and H*(s-e)*(H-s-e)/s-H+2*s > F(target)*H**2, "extra deletion")
    for k in (1, 2):
        n = (H-d)//k
        r = (H//16-d)//k-1
        require(F(r*(n-r), n)*ETA > 48//k, "extra deletion variance")
    prob = F(H//16-d, H)*F(999, 1001)
    require(prob > F(1, 17), "avoidance")
    require(1-(1-F(".68")**2)/17**2 < F(".9991")**2, "support norm")
    require((2-F(1, 2**41))/17 > F(2, 32), "mixed norm")


def overlap(p):
    grid = {a*a % p for a in range(1, p)}
    retained = grid-{1, 4}
    n = len(grid)
    pairs = list(permutations(grid, 2))
    sites = {(x+y, x*y % p) for x, y in pairs}
    lines = Counter()
    total = 0
    for a, b in pairs:
        valid = {a*i % p for i in retained} & {b*i % p for i in retained}
        require(not ({a, b} & valid), "anchor exclusion")
        counts = Counter((x-a)*(y-a)*pow((x-b)*(y-b), -1, p) % p
                         for x, y in permutations(valid, 2))
        for u, count in counts.items():
            s, t, v = (b*u-a) % p, (1-u) % p, (a*a-u*b*b) % p
            norm = pow(s or t, -1, p)
            line = tuple(i*norm % p for i in (s, t, v))
            occ = sum((s*x+t*y+v) % p == 0 for x, y in sites)
            require(count <= 2*(occ-1) and occ <= n, "partners")
            lines[line] += 1
            require(lines[line] <= 2*occ, "anchors")
            total += count
    return total


if __name__ == "__main__":
    estimates()
    print("ordered comparisons", sum(map(overlap, [11, 13, 17, 19, 23, 29, 31, 37, 41, 43])))
