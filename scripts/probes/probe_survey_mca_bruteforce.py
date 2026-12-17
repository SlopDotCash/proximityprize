
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_survey_mca_bruteforce.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

# Brute-force worst-case number of bad MCA scalars for small RS codes on multiplicative subgroups.
# Event (ABF26 Def. 4.3 / Lean mcaEvent): gamma is bad at e errors iff there is S, |S| >= n-e, with
# (u0+gamma*u1)|_S in C|_S and u1|_S not in C|_S  (equivalent to "pair not jointly explained on S").
import itertools, sys, time
import numpy as np

def subgroup(p, n):
    assert (p-1) % n == 0
    for g in range(2, p):
        # find generator of F_p^*
        x, order = 1, 0
        seen = set()
        for _ in range(p-1):
            x = x*g % p; seen.add(x)
        if len(seen) == p-1:
            h = pow(g, (p-1)//n, p)
            return [pow(h, i, p) for i in range(n)]
    raise ValueError

def parity_rows(p, pts, S, k):
    # dual of RS_k restricted to S: rows v_i * a_i^r, r=0..|S|-k-1
    S = list(S); m = len(S)
    v = []
    for i in S:
        d = 1
        for j in S:
            if j != i: d = d*(pts[i]-pts[j]) % p
        v.append(pow(d, p-2, p))
    rows = []
    for r in range(m-k):
        row = np.zeros(len(pts), dtype=np.int64)
        for idx, i in enumerate(S):
            row[i] = v[idx]*pow(pts[i], r, p) % p
        rows.append(row)
    return np.array(rows, dtype=np.int64)

def worst_bad_counts(p, n, k):
    pts = subgroup(p, n)
    r = n-k
    # representatives of F^n / C: zero on first k coordinates
    vals = np.array(list(itertools.product(range(p), repeat=r)), dtype=np.int64)
    M = vals.shape[0]
    U = np.zeros((M, n), dtype=np.int64); U[:, k:] = vals
    subsets_by_size = {m: [parity_rows(p, pts, S, k) for S in itertools.combinations(range(n), m)] for m in range(k+1, n+1)}
    # in-code indicator for u1 per subset
    res = {}
    # precompute syndromes: for subset with H (m-k rows): word in C|_S iff H @ w == 0
    # process u1 in outer loop chunks to limit memory
    best = np.zeros(n+1, dtype=np.int64)   # best[e] = max #bad gammas at e errors
    # For each pair (u0,u1): bad[gamma] minimal e needed.  minimal e = n - max |S| over witnessing S.
    for i1 in range(M):
        u1 = U[i1]
        u1_out = {m: [np.any((H @ u1) % p != 0) for H in subsets_by_size[m]] for m in subsets_by_size}
        if not any(any(v) for v in u1_out.values()):
            continue
        # maxS[u0, gamma] = largest witnessing |S| (0 if none)
        maxS = np.zeros((M, p), dtype=np.int64)
        for g in range(p):
            W = (U + g*u1) % p            # all u0 at once
            for m in sorted(subsets_by_size):
                for H, out in zip(subsets_by_size[m], u1_out[m]):
                    if not out: continue
                    ok = np.all((W @ H.T) % p == 0, axis=1)
                    maxS[ok, g] = np.maximum(maxS[ok, g], m)
        for e in range(n+1):
            cnt = np.sum(maxS >= max(n-e, 1), axis=1)  # S of size >= n-e (and >= k+1 automatically)
            best[e] = max(best[e], int(cnt.max()))
    return [int(x) for x in best]

if __name__ == "__main__":
    for (p, n, k) in [(5,4,1),(5,4,2),(13,4,1),(13,4,2),(17,4,1),(17,4,2),(7,6,3),(7,6,4),(17,8,6),(13,6,4),(13,6,3)]:
        t=time.time()
        try:
            b = worst_bad_counts(p, n, k)
        except Exception as ex:
            print(p,n,k,'ERR',ex); continue
        print(f"q={p} n={n} k={k}: max #bad scalars at e=0..{n} errors: {b}   ({time.time()-t:.1f}s)", flush=True)
