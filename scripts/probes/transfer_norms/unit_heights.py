"""How large are the cyclotomic (2-)units behind one locator-ratio comparison?
u = R(zeta^x)/R(zeta^y), R = Z_A/Z_B, A,B random disjoint d-sets (d = n/4), x,y outside.
Even if u = 1 held modulo ALL n/2 primes above p (i.e. u = 1 mod p, the most favourable
Galois-closed case), norm size forces u = 1 only if
   log2 prod_sigma (1 + |sigma u|)  <  (n/2) log2 p .
We compute the left side exactly in floating point over all n/2 embeddings and report the
ratio  [ (2/n) log2 prod (1+|sigma u|) ] / log2 p  for p ~ 2^158.  Ratio < 1 means norm size
would work under full Galois closure; ratio > 1 means it cannot."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: unit_heights.py")

import numpy as np, sys
rng = np.random.default_rng(7)
for nu in range(6, 17):
    n = 2 ** nu; d = n // 4
    ks = np.arange(1, n, 2)            # embeddings zeta -> e^{2 pi i k/n}
    vals = []
    for trial in range(6):
        perm = rng.permutation(n)
        A, B = perm[:d], perm[d:2 * d]
        x, y = perm[2 * d], perm[2 * d + 1]
        # log|sigma_k(zeta^x - zeta^a)| = log|2 sin(pi k (x-a)/n)|
        def L(t, S):
            m = (t - S) % n
            return np.log(np.abs(2 * np.sin(np.pi * np.outer(ks, m) / n))).sum(axis=1)
        ell = (L(x, A) - L(x, B)) - (L(y, A) - L(y, B))   # log|sigma u|
        lhs = np.log2(1 + np.exp(np.clip(ell, -700, 700))).sum() if ell.max() < 700 else (np.maximum(ell, 0) / np.log(2)).sum() + np.log2(1 + np.exp(-np.abs(ell))).sum()
        vals.append(lhs * 2 / n / 158.0)
    print(f"n=2^{nu}: mean over embeddings of log2(1+|sigma u|) / 158 = {np.mean(vals):.3f} (min {np.min(vals):.3f}, max {np.max(vals):.3f});  mean|log|sigma u|| ~ {np.mean(np.abs(ell)):.1f} nats", flush=True)
