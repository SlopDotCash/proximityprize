"""Merge the per-process outputs of twofull_ramified.py (n, tmin, nproc) and print, per degree m,
the third-fibre sizes found (profile (m, m-1, |A3|) with one double grid root in the second fibre).

usage: python3 summarize_ramified.py n tmin nproc
"""
import sys, json
from collections import defaultdict

if len(sys.argv) != 4:
    sys.exit("usage: summarize_ramified.py n tmin nproc")
try:
    n, tmin, nproc = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("n, tmin and nproc must be integers")
if n < 2 or n & (n - 1):
    sys.exit("n must be a power of two >= 2")
if tmin < 0:
    sys.exit("tmin must be non-negative")
if nproc < 1:
    sys.exit("nproc must be positive: zero parts is an empty census, not a result")
import os
for p in range(nproc):
    part = f"ramified_n{n}_t{tmin}_p{p}of{nproc}.json"
    if not os.path.isfile(part):
        sys.exit(f"missing census part: {part}")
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
