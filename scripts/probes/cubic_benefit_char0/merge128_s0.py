"""Merge the mu_128 two-full census, s = 0 part (twofull_lattice7.py 128 11 12 12 p, SLIST=0):
raw counts of configurations by (degree m, |A3|) over all 12 parts, the extremal classes per
degree (canonicalised across parts), whether they are x^2-pullbacks, and the MCA-instance
quantities (score m + 2|A3| against 9n/16 = 72 for m <= 31 and 9n/32 = 36 for m <= 15; benefit
|A3| against 24 and 12).
usage: python3 merge128_s0.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import json, glob
from twofull_lattice import canon_config

n = 128
raw = {}
best = {}
stats_tot = {}
files = sorted(glob.glob('twofull7_n128_t11_s0_p*of12.json'))
for f in files:
    d = json.load(open(f))
    st = d["stats"]
    for k, v in st.items():
        if isinstance(v, (int, float)):
            stats_tot[k] = stats_tot.get(k, 0) + v
    for m, cnt in st.get("raw_by_m", {}).items():
        for a3, c in cnt.items():
            raw[(int(m), int(a3))] = raw.get((int(m), int(a3)), 0) + c
    for m, lst in d.items():
        if m == "stats":
            continue
        for c, cfg in lst:
            key = canon_config(cfg[0], cfg[1], cfg[2], n) if len(cfg) == 3 else None
            best.setdefault(int(m), {})[json.dumps(key)] = (c, cfg)
print(f"parts merged: {len(files)}; totals {stats_tot}")
print("raw configurations by (m, |A3|):")
for k in sorted(raw):
    print(f"   m={k[0]:2d} |A3|={k[1]:2d}: {raw[k]}")
mx = {}
for (m, a3), c in raw.items():
    mx[m] = max(mx.get(m, 0), a3)
print("max |A3| by degree:", dict(sorted(mx.items())))
for m in sorted(best):
    for key, (c, cfg) in best[m].items():
        A1, A2, A3 = cfg
        pb = all(((x + n // 2) % n) in set(S) for S in (A1, A2) for x in S)
        print(f"   extremal m={m} |A3|={c} {'pullback' if pb else 'PRIMITIVE'}: A3={sorted(A3)}")
viol = [(m, a3) for (m, a3) in raw if (m <= 31 and (m + 2 * a3 > 72 or a3 > 24)) or (m <= 15 and (m + 2 * a3 > 36 or a3 > 12))]
print("MCA-instance violations among these (should be none):", viol)
