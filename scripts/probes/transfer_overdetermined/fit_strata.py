#!/usr/bin/env python3
"""Stratified first moment against the complete reflection-strata lists.

For each output of sym_allprimes.py (n, d, stratum) with h(p) accidental affine classes at p,
fit h(p) ~ c p^{-r} (least squares on log h over 17 < p < 1200 with h >= 2), then report the fitted r, the predicted
number of accidental triples summed over all primes p = 1 mod n above the largest observed
accident prime, and above 2x it.
Usage: fit_strata.py FILE [FILE ...]
"""
import math
import re
import sys


def primes_1mod(n, lo, hi):
    out = []
    for q in range(lo + 1, hi):
        if q % n == 1 and all(q % i for i in range(2, int(q ** 0.5) + 1)):
            out.append(q)
    return out


def affine_canon(T, n):
    best = None
    for u in range(1, n, 2):
        for t in range(n):
            img = tuple(sorted(tuple(sorted((u * x + t) % n for x in S)) for S in T))
            if best is None or img < best:
                best = img
    return best


def main():
    if len(sys.argv) < 2 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    for f in sys.argv[1:]:
        txt = open(f).read()
        m = re.search(r"n=(\d+) d=(\d+) stratum=(\w+)", txt)
        n, d, st = int(m.group(1)), int(m.group(2)), m.group(3)
        N = int(re.search(r"triples examined: (\d+)", txt).group(1))
        cls = {}
        for p, T in re.findall(r"^ACC p=(\d+) ng=\d+ T=(.*)$", txt, re.M):
            cls.setdefault(int(p), set()).add(affine_canon(eval(T), n))
        h = {p: len(v) for p, v in cls.items()}
        pts = [(math.log(p), math.log(c)) for p, c in h.items() if c >= 2 and 17 < p < 1200]
        if N == 0 or len(pts) < 3:
            print("%s: N=%d, too few points" % (f, N))
            continue
        mx = sum(x for x, _ in pts) / len(pts)
        my = sum(y for _, y in pts) / len(pts)
        slope = sum((x - mx) * (y - my) for x, y in pts) / sum((x - mx) ** 2 for x, _ in pts)
        r = -slope
        logc = my + r * mx  # h(p) ~ exp(logc) p^{-r}
        pmax = max(h)
        tail = lambda X: sum(math.exp(logc) * q ** (-r) for q in primes_1mod(n, X, 40 * X))
        print("(%d,%d) %-6s N=%-8d fitted r=%.2f  largest=%d  predicted count above largest=%.2f, above 2x=%.2f"
              % (n, d, st, N, r, pmax, tail(pmax), tail(2 * pmax)))


if __name__ == "__main__":
    main()
