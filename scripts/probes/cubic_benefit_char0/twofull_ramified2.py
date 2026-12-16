r"""DOUBLY RAMIFIED census: two double grid roots (h has two entries in {+2,-2}, at most one +2):
profiles (m-1, m-1, .) with one double root in each of the first two fibres, or (m, m-2, .) with two
double roots in the second.  Derived from twofull_ramified.py (one double root).  Derived from twofull_lattice5.py (same DFS, same exactness argument;
the leaf enumeration accepts exactly one entry -2).  A1 = {h = 1} (m points), A2 = {h < 0} (m-1 points,
one of them a double root of Q), A3 = third fibre.  Original description of the base method:
Two-full-fibre census on mu_n by cyclotomic-unit linearisation -- incremental-kernel version.

Same mathematics as twofull_lattice.py (exact characteristic-0 criterion: the third fibre of
f = Z_A1/(c Z_A2) is a class of the integer data (e_j, w_j)), same normalisation of A3 as
twofull_lattice2.py (0, 2^s in A3, A3 inside 2^s Z/n, T = smallest elements of A3).

Here the admissible h (h = 1_A1 - 1_A2, h = 0 on T, sum h = 0, e_j = e_j0 for j in T) are kept
as a kernel basis modulo the prime PR, updated incrementally when a test point is added
(constraints restricted to the current kernel).  Pruning: kernel dimension 0 mod PR implies 0
over Q.  Leaves (|T| >= tmin): every vector of the mod-PR kernel with entries in {0, +-1} is
enumerated by choosing d independent coordinates (3^d patterns, vectorised); such a vector is
an exact integer solution because |A h| < PR entrywise.  Conversely every characteristic-0
configuration with A3 containing T gives such a vector.  Leaves with d > maxdim are extended
by one more test point (configurations with A3 = T exactly are then not enumerated; counted).

usage: python3 twofull_lattice3.py n tmin [maxdim [nproc pid]]
"""
import sys, itertools, json, time
import numpy as np
from twofull_lattice import setup, edata, canon_config

PR = 2147483647
NPROC, PID = 1, 0


def nullspace_mod(C):
    """basis (columns) of {c : C c = 0} mod PR; C is r x d int64"""
    r, d = C.shape
    A = C.copy() % PR
    piv_cols = []
    rk = 0
    for col in range(d):
        if rk == r:
            break
        nz = np.nonzero(A[rk:, col])[0]
        if len(nz) == 0:
            continue
        pr = rk + nz[0]
        if pr != rk:
            A[[rk, pr]] = A[[pr, rk]]
        inv = pow(int(A[rk, col]), PR - 2, PR)
        A[rk] = (A[rk] * inv) % PR
        cv = A[:, col].copy()
        cv[rk] = 0
        idx = np.nonzero(cv)[0]
        if len(idx):
            A[idx] = (A[idx] - (cv[idx, None] * A[rk][None, :]) % PR) % PR
        piv_cols.append(col)
        rk += 1
    free = [c for c in range(d) if c not in piv_cols]
    N = np.zeros((d, len(free)), dtype=np.int64)
    for k, fc in enumerate(free):
        N[fc, k] = 1
        for i, pc in enumerate(piv_cols):
            N[pc, k] = (-A[i, fc]) % PR
    return N


def matmul_mod(A, B):
    # entries < PR < 2^31; split to avoid overflow
    A = A % PR
    B = B % PR
    lo = B & 0xFFFF
    hi = B >> 16
    r1 = (A @ lo) % PR
    r2 = (A @ hi) % PR
    return (r1 + (r2 * 65536) % PR) % PR


def ternary_vectors(K, maxdim):
    """all h in column span of K (n x d, mod PR) with entries in {0,1,-1}, h != 0"""
    n, d = K.shape
    if d == 0:
        return []
    # choose d independent rows
    Kt = K.T.copy() % PR
    rows = []
    A = Kt.copy()
    rk = 0
    pivrows = []
    for col in range(n):
        if rk == d:
            break
        nz = np.nonzero(A[rk:, col])[0]
        if len(nz) == 0:
            continue
        pr = rk + nz[0]
        if pr != rk:
            A[[rk, pr]] = A[[pr, rk]]
        inv = pow(int(A[rk, col]), PR - 2, PR)
        A[rk] = (A[rk] * inv) % PR
        cv = A[:, col].copy()
        cv[rk] = 0
        idx = np.nonzero(cv)[0]
        if len(idx):
            A[idx] = (A[idx] - (cv[idx, None] * A[rk][None, :]) % PR) % PR
        pivrows.append(col)
        rk += 1
    # A is now RREF basis (d x n) with identity on pivrows: h = sum_k h[pivrows[k]] * A[k]
    out = []
    pats = np.array(list(itertools.product((0, 1, PR - 1), repeat=d)), dtype=np.int64)
    pats = pats[np.any(pats != 0, axis=1)]
    B = A  # d x n
    for start in range(0, len(pats), 200000):
        P = pats[start:start + 200000]
        H = matmul_mod(P, B)  # (#pat) x n
        ok = np.all((H == 0) | (H == 1) | (H == PR - 1), axis=1)
        for row in H[ok]:
            h = np.where(row == PR - 1, -1, row).astype(np.int64)
            out.append(h)
    return out


def ramified_vectors(K):
    """vectors h in the column span of K (mod PR) with entries in {0, +-1} except
    exactly two entries in {+2, -2} (two double grid roots: either one on each side, giving a
    zero-full profile (m-1, m-1, .), or both on the minus side, giving (m, m-2, .)), h != 0.
    Patterns: pivot values in {0, +-1}, with at most two pivots set to +-2."""
    n, d = K.shape
    if d == 0:
        return []
    A = K.T.copy() % PR
    rk = 0
    for col in range(n):
        if rk == d:
            break
        nz = np.nonzero(A[rk:, col])[0]
        if len(nz) == 0:
            continue
        pr = rk + nz[0]
        if pr != rk:
            A[[rk, pr]] = A[[pr, rk]]
        inv = pow(int(A[rk, col]), PR - 2, PR)
        A[rk] = (A[rk] * inv) % PR
        cv = A[:, col].copy(); cv[rk] = 0
        idx = np.nonzero(cv)[0]
        if len(idx):
            A[idx] = (A[idx] - (cv[idx, None] * A[rk][None, :]) % PR) % PR
        rk += 1
    T3 = (0, 1, PR - 1)
    pats = []
    for pos in [()] + [(k,) for k in range(d)] + [(k, l) for k in range(d) for l in range(k + 1, d)]:
        for vals in itertools.product((2, PR - 2), repeat=len(pos)):
            rest = d - len(pos)
            base = np.array(list(itertools.product(T3, repeat=rest)), dtype=np.int64).reshape(-1, rest) if rest else np.zeros((1, 0), dtype=np.int64)
            P = np.zeros((base.shape[0], d), dtype=np.int64)
            others = [c for c in range(d) if c not in pos]
            if rest:
                P[:, others] = base
            for c, v in zip(pos, vals):
                P[:, c] = v
            pats.append(P)
    out = []
    for P in pats:
        for start in range(0, len(P), 200000):
            H = matmul_mod(P[start:start + 200000], A)
            is3 = (H == 0) | (H == 1) | (H == PR - 1)
            p2 = (H == 2); m2 = (H == PR - 2)
            ok = ((p2.sum(axis=1) + m2.sum(axis=1)) == 2) & np.all(is3 | p2 | m2, axis=1) & (p2.sum(axis=1) <= 1)
            for row in H[ok]:
                h = np.where(row == PR - 1, -1, np.where(row == PR - 2, -2, row)).astype(np.int64)
                out.append(h)
    return out


def census(n, tmin, maxdim=13, verbose=True):
    canon, M, rho = setup(n)
    D = M.shape[1]
    Mz = M.copy()
    Mz[0] = 0
    rhoz = rho.copy()
    rhoz[0] = 0
    found = {}
    st = {"nodes": 0, "leaves": 0, "extended": 0, "maxd": 0, "tern": 0}
    t0 = time.time()

    def constraint_rows(j, j0):
        # rows over h coordinates a = 0..n-1: e_j - e_j0 and h(j) = 0
        a = np.arange(n)
        C = (Mz[(a - j) % n] - Mz[(a - j0) % n]).T  # D x n
        e = np.zeros((1, n), dtype=np.int64)
        e[0, j] = 1
        return np.vstack([C, e])

    def add_point(K, j, j0):
        C = constraint_rows(j, j0)
        CK = matmul_mod(C, K)
        N = nullspace_mod(CK)
        return matmul_mod(K, N) if N.shape[1] else np.zeros((n, 0), dtype=np.int64)

    raw = {}
    arange_n = np.arange(n)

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
        for h in ramified_vectors(K):
            st["tern"] += 1
            if h.sum() != 0 or not np.any(h):
                continue
            hk = h.tobytes()
            if hk in raw:
                continue
            E, W = edata_fast(h)
            j0 = T[0]   # = 0 for every test set; the class of 0 does not depend on T
            A3 = tuple(j for j in range(n) if h[j] == 0 and np.array_equal(E[j], E[j0]) and W[j] == W[j0])
            A1 = tuple(a for a in range(n) if h[a] > 0)
            A2 = tuple(a for a in range(n) if h[a] < 0)
            raw[hk] = (A1, A2, A3, int(h[h > 0].sum()))   # last entry: the degree m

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
        # initial kernel: h(0)=0, sum h = 0
        C0 = np.vstack([np.ones((1, n), dtype=np.int64), np.eye(n, dtype=np.int64)[0:1]])
        K = nullspace_mod(C0)
        K = add_point(K, step, 0)
        st["nodes"] += 1
        # top-level branches: third test point j
        for j in range(2 * step, n, step):
            branch += 1
            if branch % NPROC != PID:
                continue
            K2 = add_point(K, j, 0)
            dfs([0, step, j], K2, step)
        if verbose:
            print(f"  s={s} done: {st} raw {len(raw)} t={time.time()-t0:.0f}s", flush=True)
    for v in raw.values():
        if v is None:
            continue
        A1, A2, A3, deg = v
        if len(A3) < tmin:
            continue
        key = canon_config(list(A1), list(A2), list(A3), n)
        if key not in found:
            found[key] = (deg, len(A3))
    if verbose:
        print(f"n={n} tmin={tmin}: {st}, raw {len(raw)}, configurations {len(found)}, time {time.time()-t0:.1f}s", flush=True)
    return found, st


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4, 6):
        sys.exit("usage: twofull_ramified2.py n tmin [maxdim [nproc pid]]")
    try:
        n = int(sys.argv[1])
        tmin = int(sys.argv[2])
        maxdim = int(sys.argv[3]) if len(sys.argv) > 3 else 13
        if len(sys.argv) > 5:
            NPROC, PID = int(sys.argv[4]), int(sys.argv[5])
    except ValueError:
        sys.exit("usage: twofull_ramified2.py n tmin [maxdim [nproc pid]]")
    if n < 8 or n & (n - 1) or tmin < 1 or maxdim < 0 or NPROC < 1 or not 0 <= PID < NPROC:
        sys.exit("usage: twofull_ramified2.py n tmin [maxdim [nproc pid]]")
    found, st = census(n, tmin, maxdim)
    bym = {}
    for key, (m, c) in found.items():
        bym.setdefault(m, []).append((c, key))
    res = {"stats": st}
    for m in sorted(bym):
        lst = sorted(bym[m], key=lambda z: -z[0])
        cs = sorted(set(c for c, _ in lst), reverse=True)
        cnt = {c: sum(1 for cc, _ in lst if cc == c) for c in cs}
        best = lst[0][0]
        print(f"  m={m}: |A3| counts {cnt}; max r = {2*m + best} (score {m + 2*best}, benefit {best})")
        for c, k in lst[:3]:
            if c == best:
                print("      ", [list(s) for s in k])
        res[m] = [[c, [list(s) for s in k]] for c, k in lst]
    with open(f"ramified2_n{n}_t{tmin}" + (f"_p{PID}of{NPROC}" if NPROC > 1 else "") + ".json", "w") as f:
        json.dump(res, f)
