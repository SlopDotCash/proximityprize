"""Merge the per-process outputs of twofull_ramified.py (n, tmin, nproc) and print, per degree m,
the third-fibre sizes found (profile (m, m-1, |A3|) with one double grid root in the second fibre).

usage: python3 summarize_ramified.py n tmin nproc
"""
import sys, json
from collections import defaultdict

n, tmin, nproc = map(int, sys.argv[1:4])
by_m = defaultdict(dict)
stats = []
for p in range(nproc):
    d = json.load(open(f"ramified_n{n}_t{tmin}_p{p}of{nproc}.json"))
    stats.append(d["stats"])
    for m, lst in d.items():
        if m == "stats":
            continue
        for c, k in lst:
            by_m[int(m)][json.dumps(k)] = c
print(f"ramified census on mu_{n}, |A3| >= {tmin}: parts {nproc}; leaves {sum(s['leaves'] for s in stats)}, "
      f"ramified vectors {sum(s['tern'] for s in stats)}, extended {sum(s['extended'] for s in stats)}")
if not by_m:
    print("  no ramified configuration with |A3| >=", tmin)
for m in sorted(by_m):
    cs = sorted(set(by_m[m].values()), reverse=True)
    print(f"  m={m}: |A3| values {cs}, classes {len(by_m[m])}, r = 2m - 1 + |A3| max {2*m - 1 + cs[0]}")
