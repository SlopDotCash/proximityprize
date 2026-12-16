"""Re-run the DFS of twofull_lattice6 (n, tmin) and, at every leaf whose kernel dimension exceeds
maxdim, enumerate ALL {0,+-1} kernel vectors by a chunked exhaustive search (prefix of the free
coordinates in Python, the rest vectorised), so that configurations with A3 = T exactly are not
missed.  Prints the extended leaves and the configurations found there (any |A3|)."""
import sys, itertools, time
import numpy as np
import twofull_lattice6 as L5
from twofull_lattice import setup, canon_config

PR = L5.PR

def rref_rows(K):
    n, d = K.shape
    A = K.T.copy() % PR
    rk = 0; piv = []
    for col in range(n):
        if rk == d: break
        nz = np.nonzero(A[rk:, col])[0]
        if len(nz) == 0: continue
        pr = rk + nz[0]
        if pr != rk: A[[rk, pr]] = A[[pr, rk]]
        inv = pow(int(A[rk, col]), PR - 2, PR)
        A[rk] = (A[rk] * inv) % PR
        cv = A[:, col].copy(); cv[rk] = 0
        idx = np.nonzero(cv)[0]
        if len(idx): A[idx] = (A[idx] - (cv[idx, None] * A[rk][None, :]) % PR) % PR
        piv.append(col); rk += 1
    return A, piv

def ternary_chunked(K, d2=11):
    B, piv = rref_rows(K)
    d = B.shape[0]
    d1 = max(0, d - d2)
    tail = np.array(list(itertools.product((0, 1, PR - 1), repeat=d - d1)), dtype=np.int64)
    Btail = B[d1:]
    Ttail = L5.matmul_mod(tail, Btail)
    out = []
    for pre in itertools.product((0, 1, PR - 1), repeat=d1):
        base = np.zeros(B.shape[1], dtype=np.int64)
        for c, x in zip(pre, B[:d1]):
            if c: base = (base + c * x) % PR
        H = (Ttail + base[None, :]) % PR
        ok = np.all((H == 0) | (H == 1) | (H == PR - 1), axis=1)
        for row in H[ok]:
            h = np.where(row == PR - 1, -1, row).astype(np.int64)
            if np.any(h) and h.sum() == 0:
                out.append(h)
    return out

def main(n, tmin, maxdim):
    canon, M, rho = setup(n)
    D = M.shape[1]
    Mz = M.copy(); Mz[0] = 0
    rhoz = rho.copy(); rhoz[0] = 0
    ar = np.arange(n)
    def add_point(K, j, j0):
        C = np.vstack([(Mz[(ar - j) % n] - Mz[(ar - j0) % n]).T, np.eye(n, dtype=np.int64)[j:j+1]])
        N = L5.nullspace_mod(L5.matmul_mod(C, K))
        return L5.matmul_mod(K, N) if N.shape[1] else np.zeros((n, 0), dtype=np.int64)
    ext = []
    def dfs(T, K, step):
        if K.shape[1] == 0: return
        if len(T) >= tmin:
            if K.shape[1] <= maxdim: return
            ext.append((list(T), K.copy()))
        for j in range(T[-1] + step, n, step):
            dfs(T + [j], add_point(K, j, T[0]), step)
    for s in range(0, n.bit_length() - 1):
        step = 1 << s
        if 2 * step > n: break
        C0 = np.vstack([np.ones((1, n), dtype=np.int64), np.eye(n, dtype=np.int64)[0:1]])
        K = add_point(L5.nullspace_mod(C0), step, 0)
        dfs([0, step], K, step)
    print(f"n={n} tmin={tmin}: {len(ext)} extended leaves (kernel dim > {maxdim})", flush=True)
    found = {}
    MAXENUM = int(sys.argv[4]) if len(sys.argv) > 4 else 99
    for T, K in ext:
        t0 = time.time()
        if K.shape[1] > MAXENUM:
            print(f"  T={T} dim={K.shape[1]}: NOT enumerated (dim > {MAXENUM})", flush=True)
            continue
        hs = ternary_chunked(K)
        cfgs = set()
        for h in hs:
            supp = np.nonzero(h)[0]
            E = np.zeros((n, D), dtype=np.int64); W = np.zeros(n, dtype=np.int64)
            for a in supp:
                idx = (a - ar) % n
                E += h[a] * Mz[idx]; W += h[a] * rhoz[idx]
            W %= n
            A3 = tuple(j for j in range(n) if h[j] == 0 and np.array_equal(E[j], E[0]) and W[j] == W[0])
            A1 = tuple(int(a) for a in range(n) if h[a] == 1); A2 = tuple(int(a) for a in range(n) if h[a] == -1)
            cfgs.add((A1, A2, A3))
        sizes = sorted(set((len(a), len(c)) for a, b, c in cfgs))
        print(f"  T={T} dim={K.shape[1]}: {len(hs)} ternary vectors, {len(cfgs)} configurations, (m,|A3|) pairs {sizes}, {time.time()-t0:.1f}s", flush=True)
        for c in cfgs:
            if len(c[2]) >= tmin:
                found[(len(c[0]), len(c[2]))] = found.get((len(c[0]), len(c[2])), 0) + 1
                if len(c[0]) % 2 == 1:
                    print("    ODD-DEGREE configuration:", c, flush=True)
    print("(m, |A3|) -> raw count at extended leaves, |A3| >=", tmin, ":", dict(sorted(found.items())))

if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        sys.exit("usage: extended_leaves.py n tmin maxdim [maxenum]")
    try:
        _args = [int(x) for x in sys.argv[1:]]
    except ValueError:
        sys.exit("usage: extended_leaves.py n tmin maxdim [maxenum]")
    if _args[0] < 4 or _args[0] & (_args[0] - 1) or not 1 <= _args[1] <= _args[0] or _args[2] < 0 or (len(_args) > 3 and _args[3] < 0):
        sys.exit("usage: extended_leaves.py n tmin maxdim [maxenum]")
    main(_args[0], _args[1], _args[2])  # optional argv[4]: max dimension to enumerate
