#!/usr/bin/env python3
"""Rate 1/2, level 256: flat family with depth-3 lower blocks (rooted at level 3, every path
sum C_low) and depth-1 upper blocks (rooted at level 5, path sum C_up), top x = 1 (only 192).

d-coordinates per lower block pair: the 3 internal differences of each block and the root
difference; per upper pair: the root difference (internal forced).  Costs are SEPARABLE:
cost = sum over coordinates of round(alpha * w(kind, d)), with w from the saddle-point
marginal ratios of each coordinate kind.  Exact counts N(D) and |D| (Python integers).
Reports the gain g = floor(2^22 / (2 |D|)) for the full range (need N > 256(2^128 + 2^125))
and for |F| < 2^255 (need N > 256(2^127 + 2^124)).
"""
import sys, math
from itertools import product
from functools import lru_cache

W2 = (1, 2, 1)
H = 2 ** 22


@lru_cache(None)
def states(depth, C):
    """(size, weight, dtuple, root) for complete binary block, every path sum C; bottom
    siblings forced equal automatically by the path constraint."""
    if C < 0:
        return ()
    if depth == 0:
        return ((C, W2[C], (), C),) if 0 <= C <= 2 else ()
    out = {}
    for x in range(3):
        sub = states(depth - 1, C - x)
        for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(sub, sub):
            if depth == 1:
                if r1 != r2:
                    continue
                dt = ()
            else:
                dt = (r1 - r2,) + d1 + d2
            key = (x + s1 + s2, dt, x)
            out[key] = out.get(key, 0) + W2[x] * w1 * w2
    return tuple((s, w, dt, r) for (s, dt, r), w in out.items())


def pair_table(depth, C):
    st = states(depth, C)
    agg = {}
    for (s1, w1, d1, r1), (s2, w2, d2, r2) in product(st, st):
        key = d1 + d2 + (r1 - r2,)
        p = agg.setdefault(key, {})
        p[s1 + s2] = p.get(s1 + s2, 0) + w1 * w2
    return agg


def main(Clow=4, Cup=2, alphas=(0.5, 0.75, 1.0, 1.5, 2.0)):
    low = pair_table(3, Clow)   # 4 pairs
    up = pair_table(1, Cup)     # 1 pair
    SIZE = 128
    groups = [(low, 4), (up, 1)]
    # family size
    def tot_poly(table):
        q = {}
        for p in table.values():
            for s, w in p.items():
                q[s] = q.get(s, 0) + w
        return q
    P = {0: 1}
    for table, npairs in groups:
        q = tot_poly(table)
        for _ in range(npairs):
            new = {}
            for a, x in P.items():
                for b, y in q.items():
                    if a + b <= SIZE:
                        new[a + b] = new.get(a + b, 0) + x * y
            P = new
    full = P.get(SIZE, 0)
    if full == 0:
        sys.exit(f"no flat family of size {SIZE} for Clow={Clow}, Cup={Cup}: "
                 "the search would report on an empty family")
    print(f"family (Clow={Clow}, Cup={Cup}): 2^{math.log2(full):.4f}; lower pair tuples {len(low)}")
    # saddle point
    def mean_at(u):
        tot = 0.0
        for table, npairs in groups:
            q = tot_poly(table)
            m = sum(w * u ** s for s, w in q.items())
            tot += npairs * sum(s * w * u ** s for s, w in q.items()) / m
        return tot
    lo, hi = 1e-3, 1e3
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if mean_at(mid) < SIZE:
            lo = mid
        else:
            hi = mid
    u = mid
    # marginal costs per coordinate kind: for the lower pair tuple (d_c, d_g1, d_g2 of block 1,
    # same of block 2, delta), estimate per-coordinate log-ratio from the single-coordinate
    # marginals at the saddle point
    def mass(p):
        return sum(w * u ** s for s, w in p.items())
    needs = {"full": 256 * (2 ** 128 + 2 ** 125), "sub255": 256 * (2 ** 127 + 2 ** 124)}
    for alpha in alphas:
        # non-separable cost on whole pair tuples (upper bound on what a table could do)
        polys = []
        for table, npairs in groups:
            zero = tuple(0 for _ in next(iter(table)))
            m0 = mass(table[zero])
            Q, Fc = {}, {}
            for k, p in table.items():
                c = int(round(alpha * math.log2(m0 / mass(p))))
                if c > 40:
                    continue
                Fc[c] = Fc.get(c, 0) + 1
                for s, w in p.items():
                    Q[(c, s)] = Q.get((c, s), 0) + w
            polys.append((Q, Fc, npairs))
        tot = {(0, 0): 1}
        cnt = {0: 1}
        MM = 40
        for Q, Fc, npairs in polys:
            for _ in range(npairs):
                new = {}
                for (ca, sa), xa in tot.items():
                    for (cb, sb), xb in Q.items():
                        c, s = ca + cb, sa + sb
                        if c <= MM and s <= SIZE:
                            new[(c, s)] = new.get((c, s), 0) + xa * xb
                tot = new
                newc = {}
                for ca, xa in cnt.items():
                    for cb, xb in Fc.items():
                        if ca + cb <= MM:
                            newc[ca + cb] = newc.get(ca + cb, 0) + xa * xb
                cnt = newc
        for name, need in needs.items():
            N = 0
            nd = 0
            for m in range(MM + 1):
                N += tot.get((m, SIZE), 0)
                nd += cnt.get(m, 0)
                if N > need:
                    print(f"  alpha={alpha} {name}: m={m} N=2^{math.log2(N):.3f} |D|={nd} g={H // (2 * nd)}")
                    break
            else:
                print(f"  alpha={alpha} {name}: not reached")


if __name__ == "__main__":
    # A lone CLOW was silently dropped (the defaults ran instead),
    # extra arguments were dropped, a bogus argument tracebacked in
    # int(), and a negative path sum searched an empty family.
    if len(sys.argv) not in (1, 3):
        sys.exit("usage: flat_depth3_search.py [CLOW CUP]")
    try:
        args = [int(a) for a in sys.argv[1:3]] if len(sys.argv) == 3 else [4, 2]
    except ValueError:
        sys.exit("CLOW and CUP must be integers")
    if any(c < 0 for c in args):
        sys.exit("CLOW and CUP are path sums and must be non-negative")
    main(*args)
