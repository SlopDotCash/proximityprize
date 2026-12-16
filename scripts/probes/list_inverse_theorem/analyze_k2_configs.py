#!/usr/bin/env python3
"""Analyse feasible k = 2 configurations (output of k2_t5_census): build the best centre w for each, compute its
exact list at agreement >= t (all lines through >= t graph points), and its apolar structure (d_1, b, roots of g_1 in
{0, infinity} and in G), and the D_16 x scaling orbit structure of the agreement-point pattern.
Usage: analyze_k2_configs.py file t [max]"""
import sys
from itertools import combinations
from collections import Counter
from pgtools import Fld, P62, structure

S = 16

def best_w(F, cw, T):
    p = F.p
    L = len(cw)
    classes = []
    for x in F.pts:
        d = {}
        for i, (a, b) in enumerate(cw):
            d.setdefault((a + b * x) % p, []).append(i)
        classes.append(sorted(d.items(), key=lambda kv: -len(kv[1])))
    got = [0] * L
    choice = [None] * S
    def dfs(pos):
        deficit = sum(max(0, T - g) for g in got)
        if deficit == 0:
            return True
        if pos == S or deficit > sum(len(classes[q][0][1]) for q in range(pos, S)):
            return False
        for val, mem in classes[pos]:
            for i in mem: got[i] += 1
            choice[pos] = val
            if dfs(pos + 1):
                return True
            for i in mem: got[i] -= 1
        choice[pos] = None
        return False
    if not dfs(0):
        return None, None
    # free positions: those whose chosen class does not help anyone below T is irrelevant; keep choice
    return [choice[j] if choice[j] is not None else 987654321 for j in range(S)], classes

def exact_list_lines(F, w, T):
    p = F.p
    found = {}
    for i, j in combinations(range(S), 2):
        xi, xj = F.pts[i], F.pts[j]
        b = (w[j] - w[i]) * F.inv(xj - xi) % p
        a = (w[i] - b * xi) % p
        agr = tuple(m for m in range(S) if (a + b * F.pts[m]) % p == w[m])
        if len(agr) >= T:
            found[(a, b)] = agr
    return found

def main():
    if not 3 <= len(sys.argv) <= 4:
        sys.exit("usage: analyze_k2_configs.py file t [max]")
    try:
        fn, T = sys.argv[1], int(sys.argv[2])
        mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    except ValueError:
        sys.exit("usage: analyze_k2_configs.py file t [max]")
    if not 1 <= T <= S or mx < 1:
        sys.exit("usage: analyze_k2_configs.py file t [max]")
    try:
        with open(fn, encoding="utf-8") as _source:
            if not any(line.startswith("FEAS") for line in _source):
                sys.exit("usage: analyze_k2_configs.py file t [max] (file contains no FEAS configurations)")
    except OSError as _error:
        sys.exit(f"usage: analyze_k2_configs.py file t [max] (cannot read {fn}: {_error})")
    F = Fld(P62, S)
    p = F.p
    k = 2
    stats = Counter()
    shown = 0
    for line in open(fn):
        if not line.startswith("FEAS"):
            continue
        mx -= 1
        if mx < 0:
            break
        cw = []
        for tok in line.split("|")[1].split():
            a, b = tok.split(":")
            cw.append((int(a), int(b)))
        w, classes = best_w(F, cw, T)
        if w is None:
            stats["infeasible?"] += 1
            continue
        lst = exact_list_lines(F, w, T)
        phi = F.phi_from_w(w, k)
        st = structure(F, phi, k, T - k)
        # agreement-point multiset pattern of the configuration
        sizes = sorted((len(v) for v in lst.values()), reverse=True)
        key = (len(lst), st.get('d1'), st.get('b'), st.get('mult0'), st.get('multinf'), len(st.get('groots', [])), st.get('other_deg'))
        stats[key] += 1
        if shown < 4:
            shown += 1
            print("example:", "list", len(lst), "agreement sizes", sizes, "structure", st)
            print("   agreement sets:", sorted(lst.values()))
    print("histogram (list, d1, b, mult0, multinf, #G-roots, other degree):")
    for k_, v in sorted(stats.items(), key=lambda kv: -kv[1]):
        print("  ", k_, v)

if __name__ == "__main__":
    main()
