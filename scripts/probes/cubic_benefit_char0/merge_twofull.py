"""Merge the per-process outputs of twofull_lattice4/5/6 and summarise the two-full census:
for each degree m, the counts of classes by |A3|, the maximum r, score and benefit, and the
classification of the classes with the largest third fibre as x^2-pullbacks (antipodally closed)
or primitive.  Also evaluates the MCA-instance thresholds.

usage: python3 merge_twofull.py n tmin nproc
"""
import sys, json
from collections import Counter, defaultdict


def F_full(n, M):
    best, d = 0, 1
    while d <= M:
        for c in (d, 3 * d):
            if c <= M and 3 * c <= n:
                best = max(best, c)
        d *= 2
    return best


def main(n, tmin, nproc):
    allc = {}
    for p in range(nproc):
        fn = f"twofull3_n{n}_t{tmin}_p{p}of{nproc}.json"
        d = json.load(open(fn))
        for m, lst in d.items():
            if m == "stats":
                continue
            for c, k in lst:
                if c >= tmin:
                    allc[json.dumps(k)] = (int(m), c, k)
    bym = defaultdict(list)
    for key, (m, c, k) in allc.items():
        bym[m].append((c, k))

    def pullback(k):
        return all(set((x + n // 2) % n for x in F) == set(F) for F in k)

    print(f"two-full census on mu_{n}, third fibre |A3| >= {tmin}: {len(allc)} classes")
    summary = {}
    for m in sorted(bym):
        lst = bym[m]
        cnt = Counter(c for c, _ in lst)
        best = max(cnt)
        prim = Counter((c, 'full' if c == m else 'partial', 'pullback' if pullback(k) else 'primitive') for c, k in lst)
        F = F_full(n, m)
        print(f"  m={m:2d}: |A3| counts {dict(sorted(cnt.items(), reverse=True))}; max r={2*m+best}, "
              f"score {m+2*best} (3F(n,m)={3*F}), benefit {best} (F={F}); types {dict(prim)}")
        summary[m] = {"counts": dict(cnt), "best": best,
                      "extremal": [k for c, k in lst if c == best][:6]}
    # MCA-instance checks at this quotient length
    for c_rate, label in ((4, "rate 1/4"), (8, "rate 1/8")):
        mmax = n // c_rate - 1
        Sbound = 9 * n // (4 * c_rate)
        Bbound = 3 * n // (4 * c_rate)
        worstS = max([(m + 2 * bym_best, m) for m, bym_best in ((m, max(c for c, _ in bym[m])) for m in bym) if m <= mmax], default=None)
        worstB = max([(bb, m) for m, bb in ((m, max(c for c, _ in bym[m])) for m in bym) if m <= mmax], default=None)
        print(f"  {label}: degrees m <= {mmax}: max two-full score (|A3|>={tmin}) {worstS} vs bound {Sbound}; "
              f"max two-full benefit {worstB} vs bound {Bbound}")
    json.dump({str(m): v for m, v in summary.items()}, open(f"twofull_summary_n{n}.json", "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
