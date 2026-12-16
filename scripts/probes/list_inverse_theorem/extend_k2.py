#!/usr/bin/env python3
"""Lower bounds at agreement t (default 4) for k = 2 on mu_16 by extending configurations: for each feasible
configuration (FEAS lines), every position whose value is not forced by the configuration (a 'free' position: no
member uses it) is set to every value that creates a new member; we take the best value at each free position by a
small exhaustive search and compute the exact list at agreement >= t.  Also reports the structure of the best centres.
Usage: extend_k2.py file t"""
import sys
from itertools import combinations, product
from collections import Counter
from pgtools import Fld, P62, structure
from analyze_k2_configs import best_w, exact_list_lines

S = 16

def main():
    if not 3 <= len(sys.argv) <= 4:
        sys.exit("usage: extend_k2.py file t [t0]")
    try:
        fn, T = sys.argv[1], int(sys.argv[2])
        T0 = int(sys.argv[3]) if len(sys.argv) > 3 else 5   # agreement used to build the base centre
    except ValueError:
        sys.exit("usage: extend_k2.py file t [t0]")
    if not 1 <= T <= S or not 1 <= T0 <= S:
        sys.exit("usage: extend_k2.py file t [t0]")
    try:
        with open(fn, encoding="utf-8") as _source:
            if not any(line.startswith("FEAS") for line in _source):
                sys.exit("usage: extend_k2.py file t [t0] (file contains no FEAS configurations)")
    except OSError as _error:
        sys.exit(f"usage: extend_k2.py file t [t0] (cannot read {fn}: {_error})")
    F = Fld(P62, S); p = F.p
    best = 0; bestinfo = None; hist = Counter()
    for line in open(fn):
        if not line.startswith("FEAS"):
            continue
        cw = [tuple(int(t) for t in tok.split(":")) for tok in line.split("|")[1].split()]
        w, classes = best_w(F, cw, T0)
        if w is None:
            continue
        # positions used by members (agreement of some member at that point)
        used = set()
        for (a, b) in cw:
            for m in range(S):
                if (a + b * F.pts[m]) % p == w[m]:
                    used.add(m)
        free = [m for m in range(S) if m not in used]
        # candidate values at free positions: values of lines through >= T-1 graph points among used ones
        cand = {m: set() for m in free}
        for i, j in combinations(sorted(used), 2):
            xi, xj = F.pts[i], F.pts[j]
            b = (w[j] - w[i]) * F.inv(xj - xi) % p
            a = (w[i] - b * xi) % p
            agr = [m for m in used if (a + b * F.pts[m]) % p == w[m]]
            if len(agr) >= T - len(free):
                for m in free:
                    cand[m].add((a + b * F.pts[m]) % p)
        choices = [sorted(cand[m])[:40] + [12345] for m in free]
        for vals in product(*choices):
            w2 = list(w)
            for m, v in zip(free, vals):
                w2[m] = v
            L = exact_list_lines(F, w2, T)
            hist[len(L)] += 1
            if len(L) > best:
                best = len(L)
                bestinfo = (w2, L)
    print(f"agreement {T}: best list from extensions = {best}; histogram {sorted(hist.items())}")
    if bestinfo:
        w2, L = bestinfo
        st = structure(F, F.phi_from_w(w2, 2), 2, T - 2)
        print("  structure:", st)
        print("  agreement sets:", sorted(L.values()))

if __name__ == "__main__":
    main()
