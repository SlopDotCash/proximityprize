#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 24: light ternary accidents against the counting law.

Input: output lines of s16_l24_light_mitm (exact counts of ternary elements of weight w of the
ideal A_z, per (n, p, z, w)).  For each (n, p, z) the observed number of accident orbits of
weight <= wmax is compared with the counting expectation E = sum_w binom(h,w) 2^w / (n p^z).
The norm law permits a weight-w accident whenever p^z <= w^(h/2); that holds in every instance
here, so every instance with E << 1 separates the two laws.
Outliers (an accident with E < 0.01) are tested for the arithmetic cause found in lane 17:
a small power 2^k (k <= 64) lying in mu_n modulo p.
"""
import math
import re
import sys
from collections import defaultdict

LINE = re.compile(r"n=(\d+) p=(\d+) z=(\d+) w=(\d+) vectors=(\d+) orbits=([\d.]+) expected_vectors=(\S+)")


def small_power_of_two_in_mu(n, p):
    # least k with (2^k)^n = 1 mod p
    for k in range(1, 65):
        if pow(2, k * n, p) == 1:
            return k
    return None


def main(paths):
    inst = defaultdict(lambda: [0.0, 0, {}, 0])  # E, orbits, per-weight orbits, wmax
    for path in paths:
        for line in open(path):
            m = LINE.search(line)
            if not m:
                continue
            n, p, z, w, vec = (int(m.group(i)) for i in range(1, 6))
            ev = float(m.group(7))
            r = inst[(n, p, z)]
            r[0] += ev / n
            r[1] += vec // n
            if vec:
                r[2][w] = vec // n
            r[3] = max(r[3], w)
    for n in sorted({k[0] for k in inst}):
        keys = sorted(k for k in inst if k[0] == n)
        print(f"=== n = {n}: {len(keys)} (p, z) instances, weights <= {inst[keys[0]][3]}")
        bins = defaultdict(lambda: [0, 0, 0.0, 0, 0.0])
        for k in keys:
            E, o, _, _ = inst[k]
            b = max(min(math.floor(math.log10(E)) if E > 0 else -9, 3), -6)
            bins[b][0] += 1
            bins[b][1] += (o > 0)
            bins[b][2] += 1 - math.exp(-E)
            bins[b][3] += o
            bins[b][4] += E
        print("  log10 E    instances  with accident  model   orbits observed  orbits expected")
        for b in sorted(bins):
            c, a, pa, o, e = bins[b]
            print(f"  [{b:>3},{b+1:>3})  {c:9d}  {a:13d}  {pa:6.2f}  {o:15d}  {e:15.2f}")
        print("  outliers (accident with E < 0.01):")
        for k in keys:
            E, o, per, _ = inst[k]
            if o > 0 and E < 0.01:
                kk = small_power_of_two_in_mu(n, k[1])
                print(f"    p={k[1]} z={k[2]} E={E:.2e} orbits by weight={per}"
                      f" least k with 2^k in mu_n: {kk}")


if __name__ == "__main__":
    main(sys.argv[1:])
