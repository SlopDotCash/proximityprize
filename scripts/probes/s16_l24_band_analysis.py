#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 24: compare the exact band census with the counting and norm laws.

Input: the census lines written by s16_l24_band_census.gp (one line per (n, p, z)).
For each line with a complete answer about ternary elements of the ideal A_z we have
  exists(n,p,z) = 1  if a nonzero ternary c lies in A_z (wt = its minimum weight),
                = 0  if the enumeration to squared length h was complete and found none.
Models (h = n/2, window K = 2z, so K/n = z/h):
  * counting: ternary vectors of weight w number N_w = C(h,w) 2^w; the ideal is stable under
    multiplication by zeta, so solutions come in orbits of 2h (= n) vectors.  Expected number
    of solution orbits of weight <= w: mu_w = sum_{v<=w} N_v / (n p^z).  Model probability that
    an accident exists: 1 - exp(-mu_h).  Predicted minimum weight: least w with mu_w >= 1/2.
  * norm (AM-GM + Parseval, in tree): a ternary element of weight w has p^z <= w^(h/2), so
    w >= p^(2z/h); and no ternary element at all once p^z > h^(h/2).
  * MDS / BCH (in tree) and odd Newton (lane 17): w >= z + 1.
Output: per n, a calibration table of observed existence against the model probability,
the largest z with an accident per prime against both laws, and the minimum weights.
"""
import math
import re
import sys
from collections import defaultdict

LINE = re.compile(r"n=(\d+) p=(\d+) log2p=([\d.]+) z=(\d+) K/n=([\d.]+) lam=(-?\d+) wt=(\w+) "
                  r"e2=(\w+) done=(\d+) cnt=(\d+)")


def log_orbits(h, n, w_max):
    """log of sum_{v=1..w_max} C(h,v) 2^v / n."""
    tot = sum(math.comb(h, v) * 2 ** v for v in range(1, w_max + 1))
    return math.log(tot) - math.log(n)


def main(paths):
    rows = []
    for path in paths:
        for line in open(path):
            m = LINE.search(line)
            if not m:
                continue
            n, p, lp, z, kn, lam, wt, e2, done, cnt = m.groups()
            n, p, z, done = int(n), int(p), int(z), int(done)
            h = n // 2
            wt = None if wt == "none" else int(wt)
            if wt is None and done < h:
                continue  # incomplete, no verdict
            rows.append((n, p, z, wt))
    byn = defaultdict(list)
    for r in rows:
        byn[r[0]].append(r)
    for n in sorted(byn):
        h = n // 2
        data = byn[n]
        print(f"=== n = {n}  (h = {h}), {len(data)} complete (p, z) instances,"
              f" {len({r[1] for r in data})} primes")
        # calibration
        bins = defaultdict(lambda: [0, 0, 0.0])
        lo_all = log_orbits(h, n, h)
        for (_, p, z, wt) in data:
            lmu = (lo_all - z * math.log(p)) / math.log(10)
            b = math.floor(lmu)
            b = max(min(b, 6), -12)
            mu = 10 ** lmu
            prob = 1 - math.exp(-mu) if lmu < 6 else 1.0
            bins[b][0] += 1
            bins[b][1] += (wt is not None)
            bins[b][2] += prob
        # instances where the norm law still permits a ternary accident (p^z <= h^(h/2))
        # but the counting law expects fewer than 10^-3 accident orbits
        gap = [(p, z, wt) for (_, p, z, wt) in data
               if z * math.log(p) <= (h / 2) * math.log(h)
               and (lo_all - z * math.log(p)) / math.log(10) < -3]
        print(f"  norm-permitted but counting-forbidden (mu < 1e-3) instances: {len(gap)},"
              f" with an accident: {sum(1 for r in gap if r[2] is not None)}")
        print("  log10(expected accident orbits)  instances  observed with accident  model expectation")
        for b in sorted(bins):
            c, o, e = bins[b]
            lab = f"[{b},{b+1})" if -12 < b < 6 else ("<= -11" if b == -12 else ">= 6")
            print(f"  {lab:>10}  {c:9d}  {o:22d}  {e:17.2f}")
        # largest z with an accident, per prime
        perp = defaultdict(dict)
        for (_, p, z, wt) in data:
            perp[p][z] = wt
        print("  per prime: z* = largest z with a ternary accident (complete above);"
              " alpha = z* log2 p / h;  counting law alpha ~ log2 3 = 1.585 (minus orbit"
              f" correction log2(n)/h = {math.log2(n)/h:.3f}); norm law alpha <= log2(h)/2 = {math.log2(h)/2:.3f}")
        alphas = []
        for p in sorted(perp):
            zs = perp[p]
            acc = [z for z, w in zs.items() if w is not None]
            nonacc = [z for z, w in zs.items() if w is None]
            if not acc:
                continue
            zstar = max(acc)
            # completeness: every z above zstar that we tested has no accident
            ok = all(z in nonacc for z in range(zstar + 1, max(zs) + 1))
            if not ok:
                continue
            a = zstar * math.log2(p) / h
            # counting-predicted z*: largest z with expected orbits >= 1/2 (probability ~ 0.4)
            zc = max([z for z in range(1, h) if lo_all - z * math.log(p) >= math.log(0.5)] or [0])
            zn = math.floor((h / 2) * math.log(h) / math.log(p))
            alphas.append((p, zstar, zc, zn, a))
        print(f"  {'p':>22} {'log2p':>6} {'z*':>3} {'z_count':>7} {'z_norm':>6} {'alpha':>6}")
        for (p, zs, zc, zn, a) in alphas:
            print(f"  {p:>22} {math.log2(p):6.2f} {zs:3d} {zc:7d} {zn:6d} {a:6.3f}")
        if alphas:
            over = sum(1 for r in alphas if r[1] > r[2])
            under = sum(1 for r in alphas if r[1] < r[2])
            print(f"  z* above the counting prediction: {over}; equal: {len(alphas)-over-under};"
                  f" below: {under};  max alpha = {max(r[4] for r in alphas):.3f}")
        # minimum weights vs prediction at each (p, z) with an accident
        print("  minimum ternary weight at each (p, z) with an accident:"
              " observed - predicted (counting), histogram")
        diffs = defaultdict(int)
        normgap = []
        for (_, p, z, wt) in data:
            if wt is None:
                continue
            wpred = next((w for w in range(1, h + 1)
                          if log_orbits(h, n, w) - z * math.log(p) >= math.log(0.5)), h + 1)
            diffs[wt - wpred] += 1
            normgap.append(wt / max(p ** (2 * z / h), 1))
        for d in sorted(diffs):
            print(f"    {d:+3d}: {diffs[d]}")
        if normgap:
            print(f"  ratio of minimum weight to the norm lower bound p^(2z/h): min {min(normgap):.2f},"
                  f" median {sorted(normgap)[len(normgap)//2]:.2f}")


if __name__ == "__main__":
    main(sys.argv[1:])
