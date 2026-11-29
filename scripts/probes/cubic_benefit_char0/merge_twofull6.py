"""Merge per-process outputs of twofull_lattice6 (only the largest-|A3| classes of each degree are
canonicalised; raw counts for the rest).  Prints, for each degree m, the maximal |A3| over all
parts, the raw counts by |A3|, the extremal classes (pullback / primitive), and the MCA-instance
checks at this quotient length.

usage: python3 merge_twofull6.py n tmin nproc
"""
import sys, json
from collections import defaultdict


def F_full(n, M):
    best, d = 0, 1
    while d <= M:
        for c in (d, 3 * d):
            if c <= M and 3 * c <= n:
                best = max(best, c)
        d *= 2
    return best


def main(n, tmin, nproc):
    raw = defaultdict(lambda: defaultdict(int))
    ext = defaultdict(dict)
    extended = 0
    for p in range(nproc):
        d = json.load(open(f"twofull3_n{n}_t{tmin}_p{p}of{nproc}.json"))
        st = d["stats"]
        extended += st.get("extended", 0)
        for m, cnts in st.get("raw_by_m", {}).items():
            for c, k in cnts.items():
                raw[int(m)][int(c)] += k
        for m, lst in d.items():
            if m == "stats":
                continue
            for c, k in lst:
                ext[int(m)][json.dumps(k)] = (c, k)
    pull = lambda k: all(set((x + n // 2) % n for x in F) == set(F) for F in k)
    print(f"two-full census on mu_{n}, |A3| >= {tmin}; extended leaves {extended}")
    best = {}
    for m in sorted(raw):
        b = max(raw[m])
        best[m] = b
        exts = [v for v in ext[m].values() if v[0] == b]
        types = defaultdict(int)
        for c, k in exts:
            types['pullback' if pull(k) else 'primitive'] += 1
        print(f"  m={m:3d}: raw counts by |A3| {dict(sorted(raw[m].items(), reverse=True))}; max |A3| = {b}: "
              f"r = {2*m+b}, score {m+2*b} (3F={3*F_full(n,m)}), benefit {b} (F={F_full(n,m)}); extremal classes {len(exts)} {dict(types)}")
    odd = sorted(m for m in raw if m % 2 == 1)
    print("  odd degrees present:", odd)
    for c_rate, label in ((4, "rate 1/4"), (8, "rate 1/8")):
        mmax = n // c_rate - 1
        S = max([(m + 2 * best[m], m) for m in best if m <= mmax], default=None)
        B = max([(best[m], m) for m in best if m <= mmax], default=None)
        print(f"  {label}: m <= {mmax}: max two-full score {S} vs {9*n//(4*c_rate)}; benefit {B} vs {3*n//(4*c_rate)}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
