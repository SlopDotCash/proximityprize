r"""Two-full-fibre census on mu_n restricted to selected degrees (driver for quartet_search.py).

Same mathematics and the same depth-first search as twofull_lattice6.py (copied unchanged into
this directory from scripts/probes/cubic_benefit_char0/): the third fibre of
f = Z_A1 / (c Z_A2) is a class of the integer ray-sum data (e_j, w_j) of h = 1_A1 - 1_A2, by the
multiplicative independence of the cyclotomic units 1 - zeta^u (u odd mod sign).  The search
fixes a normalised test set T inside A3 (0 and 2^s in T, T inside 2^s Z/n), keeps the kernel of the
integer conditions modulo the prime 2^31 - 1, and enumerates the {0, +-1} vectors of the kernel at
every leaf with |T| = tmin.  Leaves whose kernel dimension exceeds maxdim are extended by one more
test point; the number of such leaves is reported in "extended" (configurations with A3 = T
exactly are then not enumerated).  A run is complete for |A3| >= tmin when extended = 0.

Difference from twofull_lattice6.py: every raw configuration with |A3| >= tmin and degree m in
the requested set is canonicalised (not only the extremal ones), and the output records the
"extended" count so that completeness can be checked.

usage: python3 twofull_census.py n tmin maxdim degrees(comma list) nproc pid
output: census_n{n}_t{tmin}_m{degrees}_p{pid}of{nproc}.json
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) != 7):
    _sys.exit("usage: twofull_census.py N TMIN MAXDIM DEGREES NPROC PID")

import sys, json, time
import numpy as np
import twofull_lattice6 as L6
from twofull_lattice import setup, canon_config


def run(n, tmin, maxdim, degrees, nproc, pid):
    L6.NPROC, L6.PID = nproc, pid
    PR = L6.PR
    canon, M, rho = setup(n)
    D = M.shape[1]
    Mz = M.copy()
    Mz[0] = 0
    rhoz = rho.copy()
    rhoz[0] = 0
    st = {"nodes": 0, "leaves": 0, "extended": 0, "maxd": 0, "tern": 0}
    raw = {}
    arange_n = np.arange(n)
    t0 = time.time()

    def constraint_rows(j, j0):
        a = np.arange(n)
        C = (Mz[(a - j) % n] - Mz[(a - j0) % n]).T
        e = np.zeros((1, n), dtype=np.int64)
        e[0, j] = 1
        return np.vstack([C, e])

    def add_point(K, j, j0):
        C = constraint_rows(j, j0)
        CK = L6.matmul_mod(C, K)
        N = L6.nullspace_mod(CK)
        return L6.matmul_mod(K, N) if N.shape[1] else np.zeros((n, 0), dtype=np.int64)

    def edata_fast(h):
        supp = np.nonzero(h)[0]
        E = np.zeros((n, D), dtype=np.int64)
        Wv = np.zeros(n, dtype=np.int64)
        for a in supp:
            idx = (a - arange_n) % n
            E += h[a] * Mz[idx]
            Wv += h[a] * rhoz[idx]
        return E, Wv % n

    def leaf(T, K):
        st["leaves"] += 1
        d = K.shape[1]
        st["maxd"] = max(st["maxd"], d)
        for h in L6.ternary_vectors(K, maxdim):
            st["tern"] += 1
            if h.sum() != 0 or not np.any(h):
                continue
            m_ = int((h == 1).sum())
            if m_ not in degrees:
                continue
            hk = h.tobytes()
            if hk in raw:
                continue
            E, W = edata_fast(h)
            j0 = T[0]
            A3 = tuple(j for j in range(n) if h[j] == 0 and np.array_equal(E[j], E[j0]) and W[j] == W[j0])
            A1 = tuple(a for a in range(n) if h[a] == 1)
            A2 = tuple(a for a in range(n) if h[a] == -1)
            raw[hk] = (A1, A2, A3)

    def dfs(T, K, step):
        st["nodes"] += 1
        if K.shape[1] == 0:
            return
        if len(T) >= tmin:
            if K.shape[1] <= maxdim:
                leaf(T, K)
                return
            st["extended"] += 1
        for j in range(T[-1] + step, n, step):
            K2 = add_point(K, j, T[0])
            dfs(T + [j], K2, step)

    branch = 0
    for s in range(0, n.bit_length() - 1):
        step = 1 << s
        if 2 * step > n:
            break
        C0 = np.vstack([np.ones((1, n), dtype=np.int64), np.eye(n, dtype=np.int64)[0:1]])
        K = L6.nullspace_mod(C0)
        K = add_point(K, step, 0)
        st["nodes"] += 1
        for j in range(2 * step, n, step):
            branch += 1
            if branch % nproc != pid:
                continue
            K2 = add_point(K, j, 0)
            dfs([0, step, j], K2, step)
        print(f"  s={s} done: {st} raw {len(raw)} t={time.time()-t0:.0f}s", flush=True)
    found = {}
    for v in raw.values():
        A1, A2, A3 = v
        if len(A3) < tmin:
            continue
        key = canon_config(list(A1), list(A2), list(A3), n)
        found[key] = (len(A1), len(A3))
    return found, st


if __name__ == "__main__":
    # Refuse impossible parameters before enumerating: a pid outside
    # [0, nproc) took no branch and still wrote a census file whose
    # stats say extended == 0, an unusable degree set or tmin > n did
    # the same, and non-numeric values tracebacked. An empty-but-
    # complete census silently empties the quartet search built on it.
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4] + sys.argv[5:7]) or not all(x.isascii() and x.isdigit() for x in sys.argv[4].split(",")):
        sys.exit("usage: twofull_census.py N TMIN MAXDIM DEGREES NPROC PID")
    try:
        n = int(sys.argv[1])
        tmin = int(sys.argv[2])
        maxdim = int(sys.argv[3])
        degrees = set(int(x) for x in sys.argv[4].split(","))
        nproc, pid = int(sys.argv[5]), int(sys.argv[6])
    except ValueError:
        sys.exit("usage: twofull_census.py N TMIN MAXDIM DEGREES NPROC PID "
                 "(all integers; DEGREES is a comma list)")
    if n < 8 or n & (n - 1):
        sys.exit(f"n must be a power of two >= 8, got {n}")
    if not 1 <= tmin <= n:
        sys.exit(f"tmin must satisfy 1 <= tmin <= n, got tmin={tmin} n={n}")
    if maxdim < 0:
        sys.exit(f"maxdim must be non-negative, got {maxdim}")
    if not degrees or any(not 1 <= d <= n // 2 for d in degrees):
        sys.exit(f"degrees must be non-empty with 1 <= degree <= n//2, got {sorted(degrees)}")
    if nproc < 1 or not 0 <= pid < nproc:
        sys.exit(f"need nproc >= 1 and 0 <= pid < nproc, got nproc={nproc} pid={pid}")
    found, st = run(n, tmin, maxdim, degrees, nproc, pid)
    out = {"n": n, "tmin": tmin, "maxdim": maxdim, "degrees": sorted(degrees),
           "nproc": nproc, "pid": pid, "stats": st,
           "classes": [[list(map(list, k)), m, c] for k, (m, c) in found.items()]}
    tag = "-".join(str(x) for x in sorted(degrees))
    fn = f"census_n{n}_t{tmin}_m{tag}_p{pid}of{nproc}.json"
    with open(fn, "w") as f:
        json.dump(out, f)
    print(f"n={n} tmin={tmin} degrees={sorted(degrees)}: {len(found)} classes, stats {st} -> {fn}")
