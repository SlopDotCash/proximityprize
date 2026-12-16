"""Exhaustive characteristic-zero census of three-fibre configurations on mu_n (n = 8, 16).

For every degree m with 2m+2 <= n we enumerate all configurations with benefit r - 2m >= 2
(the generic value is 1) as follows (WLOG fibre sizes a1 >= a2 >= a3 by a Moebius change of
the target):
    P = Z_{A1} U, Q = Z_{A2} V,  deg U <= u = m - a1, deg V <= v = m - a2,
and the third fibre is the set of x outside A1 u A2 with Z_{A1}(x)U(x) - Z_{A2}(x)V(x) = 0.
For fixed (A1, A2) this is a hyperplane-incidence problem for the vectors
    l_x = (Z_{A1}(x) x^i (i <= u) | -Z_{A2}(x) x^j (j <= v))  in F^{u+v+2};
we enumerate every hyperplane spanned by u+v+1 of them.  A1 runs over orbit
representatives of the affine group i -> t i + b (t odd), which acts on characteristic-zero
configurations (rotation and Galois); A2 runs over all subsets of the complement.

The search runs over F_p with p = 2013265921 (every characteristic-zero configuration reduces
to a valid F_p configuration, so the search is complete for characteristic 0).  Every
candidate is then (a) gcd-reduced and re-counted over F_p, and (b) certified or refuted in
characteristic 0 with cb_lib.char0_rank (rank at all Galois conjugates modulo a prime above
twice the Hadamard bound).

Output: for each exact reduced degree m', the maximum r over characteristic-0 configurations
and the list of extremal configurations up to symmetry.
"""

import sys as _sys

if __name__ == "__main__":
    if len(_sys.argv) != 2:
        _sys.exit("usage: search_small.py N")
    try:
        if int(_sys.argv[1]) not in (8, 16):
            raise ValueError
    except ValueError:
        _sys.exit("usage: search_small.py N")

import sys, itertools, json, time
from cb_lib import *

def orbit_reps(n, a):
    seen = set()
    reps = []
    for S in itertools.combinations(range(n), a):
        c = canon_set(S, n)
        if c not in seen:
            seen.add(c)
            reps.append(c)
    return reps


def locator_vals(S, n, g, p):
    """Z_S(g^i) for all i"""
    pts = [pow(g, i, p) for i in range(n)]
    vals = []
    for i in range(n):
        x = pts[i]
        v = 1
        for s in S:
            v = v * (x - pts[s]) % p
        vals.append(v)
    return vals


def hyperplanes(vecs, D, p, need):
    """all maximal subsets (as frozensets of indices) of vecs lying in a common hyperplane of
    F_p^D, of size >= need, together with a normal vector"""
    s = len(vecs)
    found = {}
    if s < need:
        return found
    if D == 1:
        return found
    # if all vectors lie in a hyperplane
    if rank_mod(vecs, p) < D:
        ker = kernel_mod(vecs, D, p)
        found[frozenset(range(s))] = ker[0]
        return found
    for T in itertools.combinations(range(s), D - 1):
        rows = [vecs[i] for i in T]
        ker = kernel_mod(rows, D, p)
        if len(ker) != 1:
            continue
        w = ker[0]
        Z = frozenset(i for i in range(s) if sum(a * b for a, b in zip(vecs[i], w)) % p == 0)
        if len(Z) >= need and Z not in found:
            found[Z] = w
    return found


def census(n, p=P1, verbose=True):
    g = primitive_nth_root(n, p)
    pts = [pow(g, i, p) for i in range(n)]
    results = {}  # canonical config -> (m', r')
    stats = {}
    t0 = time.time()
    for m in range(2, n // 2):
        if 2 * m + 2 > n:
            break
        cnt_pairs = 0
        cnt_cand = 0
        for a1 in range((2 * m + 2 + 2) // 3, m + 1):
            reps = orbit_reps(n, a1)
            for A1 in reps:
                Z1 = locator_vals(A1, n, g, p)
                comp1 = [i for i in range(n) if i not in A1]
                a2min = max(1, -(-(2 * m + 2 - a1) // 2))
                for a2 in range(a2min, a1 + 1):
                    u, v = m - a1, m - a2
                    D = u + v + 2
                    for A2 in itertools.combinations(comp1, a2):
                        cnt_pairs += 1
                        A2s = set(A2)
                        rem = [i for i in comp1 if i not in A2s]
                        if len(rem) < D:
                            continue
                        Z2 = locator_vals(A2, n, g, p)
                        vecs = []
                        for i in rem:
                            x = pts[i]
                            row = []
                            xp = 1
                            for _ in range(u + 1):
                                row.append(Z1[i] * xp % p)
                                xp = xp * x % p
                            xp = 1
                            for _ in range(v + 1):
                                row.append((-Z2[i] * xp) % p)
                                xp = xp * x % p
                            vecs.append(row)
                        hp = hyperplanes(vecs, D, p, D)
                        for Zset, w in hp.items():
                            cnt_cand += 1
                            Ucoef = w[:u + 1]
                            Vcoef = w[u + 1:]
                            # P = Z_A1 * U, Q = Z_A2 * V as coefficient lists
                            Pc = polyfromroots(A1, pts, p)
                            Pc = pmul(Pc, Ucoef, p)
                            Qc = polyfromroots(A2, pts, p)
                            Qc = pmul(Qc, Vcoef, p)
                            mr, S1, S2, S3 = reduce_pair(Pc, Qc, n, g, p)
                            key = canon_config(S1, S2, S3, n)
                            if key not in results:
                                results[key] = (mr, len(S1) + len(S2) + len(S3))
        stats[m] = (cnt_pairs, cnt_cand)
        if verbose:
            print(f"n={n} m={m}: pairs={cnt_pairs} candidates={cnt_cand} distinct-so-far={len(results)} t={time.time()-t0:.1f}s", flush=True)
    return results, stats


def polyfromroots(S, pts, p):
    c = [1]
    for s in S:
        x = pts[s]
        nc = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            nc[i + 1] = (nc[i + 1] + a) % p
            nc[i] = (nc[i] - a * x) % p
        c = nc
    return c


def pmul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return out


if __name__ == "__main__":
    n = int(sys.argv[1])
    res, stats = census(n)
    # characteristic-zero certification of every distinct candidate
    by_m = {}
    for key, (mr, r) in res.items():
        S1, S2, S3 = key
        ok = char0_valid(list(S1), list(S2), list(S3), mr, n)
        by_m.setdefault(mr, []).append((r, ok, key))
    out = {}
    print()
    print(f"=== n = {n}: characteristic-0 maxima of r at exact reduced degree m (benefit>=2 configurations) ===")
    for mr in sorted(by_m):
        lst = by_m[mr]
        c0 = [x for x in lst if x[1]]
        acc = [x for x in lst if not x[1]]
        if c0:
            R = max(x[0] for x in c0)
            ext = sorted(set(x[2] for x in c0 if x[0] == R))
        else:
            R = None
            ext = []
        Rall = max(x[0] for x in lst)
        print(f"m'={mr}: char0 max r={R} (benefit {None if R is None else R-2*mr}, score {None if R is None else 2*R-3*mr}), "
              f"F={F_full(n, mr)}; #char0 classes={len(c0)}, #F_p-only classes={len(acc)} (max r among them {max([x[0] for x in acc], default=None)})")
        for e in ext[:12]:
            print("    extremal:", [list(s) for s in e])
        if len(ext) > 12:
            print(f"    ... {len(ext)} extremal classes")
        out[mr] = {"max_r_char0": R, "F": F_full(n, mr), "n_char0_classes": len(c0), "n_fp_only": len(acc),
                   "extremal": [[list(s) for s in e] for e in ext],
                   "all_char0": sorted([[x[0], [list(s) for s in x[2]]] for x in c0], key=lambda z: -z[0])}
    with open(f"census_n{n}.json", "w") as f:
        json.dump(out, f, indent=1)
