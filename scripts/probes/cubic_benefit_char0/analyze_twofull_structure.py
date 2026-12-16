"""Structure of the primitive (non-pullback) two-full classes in the exact censuses of mu_32
(|A3| >= 4) and mu_64 (|A3| >= 6).

For each class (A1, A2, A3) (A1, A2 full of size m, A3 = grid part of the third fibre):
  * pullback  <=> A1, A2 (hence A3) invariant under i -> i + n/2;
  * for primitive classes: rotate so that A3 has the fewest points in the odd class, report the
    2-adic distribution of A3 (counts by residue mod 2, 4, 8), whether A1, A2 are antipodal on the
    odd class / on each class mod 4, and the multiplier-translation stabiliser.
Exact combinatorics only (the classes themselves were certified in the census runs).
usage: python3 analyze_twofull_structure.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: analyze_twofull_structure.py")

import json, glob
from collections import Counter


def load(n):
    import os as _os
    import sys as _sys
    out = []
    if n == 32:
        files = ['twofull3_n32_t4.json']
    else:
        files = sorted(glob.glob('twofull3_n64_t6_p*of8.json'))
    if not files or any(not _os.path.isfile(_f) for _f in files):
        _sys.exit("usage: analyze_twofull_structure.py (run from the directory containing twofull3_n32_t4.json and the twofull3_n64_t6_p*of8.json census files)")
    seen = set()
    for f in files:
        d = json.load(open(f))
        for m, lst in d.items():
            if m == 'stats':
                continue
            for c, cfg in lst:
                key = json.dumps(cfg)
                if key in seen:
                    continue
                seen.add(key)
                out.append((int(m), [list(s) for s in cfg]))
    if not out:
        _sys.exit(f"usage: analyze_twofull_structure.py (the n={n} census files contain no classes)")
    return out


def antipodal_on(S, n, cls_mod, cls):
    """is S n S-restricted-to-class invariant under +n/2 ?"""
    part = {x for x in S if x % cls_mod == cls}
    return all(((x + n // 2) % n) in part for x in part)


def stabiliser(cfg, n):
    A1, A2, A3 = (frozenset(s) for s in cfg)
    st = []
    for t in range(1, n, 2):
        for b in range(n):
            img = [frozenset((t * x + b) % n for x in S) for S in (A1, A2, A3)]
            # allow swapping the two full fibres
            if img[2] == A3 and ({img[0], img[1]} == {A1, A2}):
                st.append((t, b, img[0] == A1))
    return st


def analyse(n):
    res = load(n)
    prim = []
    for m, (A1, A2, A3) in res:
        pb = all(((x + n // 2) % n) in set(S) for S in (A1, A2) for x in S)
        if not pb:
            prim.append((m, A1, A2, A3))
    print(f"n = {n}: {len(res)} classes, {len(prim)} primitive (not antipodal)")
    for m, A1, A2, A3 in prim:
        # rotate by 1 if A3 has fewer even points than odd points
        ev = sum(1 for x in A3 if x % 2 == 0)
        od = len(A3) - ev
        if od > ev:
            A1, A2, A3 = ([(x + 1) % n for x in S] for S in (A1, A2, A3))
            ev, od = od, ev
        A3c = Counter(x % 8 for x in A3)
        anti_odd = [antipodal_on(S, n, 2, 1) for S in (A1, A2)]
        anti_2m4 = [antipodal_on(S, n, 4, 2) for S in (A1, A2)]
        anti_0m4 = [antipodal_on(S, n, 4, 0) for S in (A1, A2)]
        quarter_odd = [all(((x + n // 4) % n) in set(S) for x in S if x % 2 == 1) for S in (A1, A2)]
        st = stabiliser((A1, A2, A3), n)
        print(f"  m={m:2d} |A3|={len(A3)} A3 even/odd = {ev}/{od}  A3 mod 8: {dict(sorted(A3c.items()))}")
        print(f"      A1 = {sorted(A1)}\n      A2 = {sorted(A2)}\n      A3 = {sorted(A3)}")
        print(f"      odd parts antipodal {anti_odd}; 2 mod 4 antipodal {anti_2m4}; 0 mod 4 antipodal {anti_0m4};"
              f" odd parts quarter-closed {quarter_odd}")
        print(f"      stabiliser (t, b, fixes-fibres): {st}")


if __name__ == "__main__":
    analyse(32)
    analyse(64)
