#!/usr/bin/env python3
"""Census toolkit for RS[F_p, mu_n, k] lists (n <= 16 or 32 with small k), numpy-vectorised.

* Field F_p, p = 2013265921 = 15*2^27 + 1 (products of two residues fit in int64).
  Every reported maximiser is re-verified over the 61-bit prime of inv_lib.py (and P1) by
  inv_census_verify.py, so a char-p accident at this small prime cannot enter a reported number.
* All codewords at agreement >= k are interpolants of k-subsets; we precompute the n x k
  Lagrange matrices of all k-subsets, so the agreement profile of a word costs one matrix product.
* apolar(): minimal apolar generator g_1 of the syndrome (Hankel kernel), its degree d_1,
  balance b = d_1 - r - 1, and whether g_1 splits over {0, infinity} cup mu_n ("G-split").
"""
import numpy as np
from itertools import combinations
import random

p = 2013265921

def inv(a):
    return pow(int(a) % p, p - 2, p)

class Census:
    def __init__(self, n, k, prime=p):
        self.n, self.k = n, k
        self.p = prime
        g = 2
        while True:
            z = pow(g, (self.p - 1) // n, self.p)
            if pow(z, n // 2, self.p) != 1:
                break
            g += 1
        self.z = z
        self.pts = [pow(z, j, self.p) for j in range(n)]
        self.subsets = list(combinations(range(n), k))
        M = np.zeros((len(self.subsets), n, k), dtype=np.int64)
        P_ = self.p
        for si, K in enumerate(self.subsets):
            xs = [self.pts[i] for i in K]
            for a, ia in enumerate(K):
                den = 1
                for b_, ib in enumerate(K):
                    if b_ != a:
                        den = den * (xs[a] - xs[b_]) % P_
                dinv = pow(den, P_ - 2, P_)
                for x in range(n):
                    if x in K:
                        M[si, x, a] = 1 if x == ia else 0
                        continue
                    num = 1
                    for b_, ib in enumerate(K):
                        if b_ != a:
                            num = num * (self.pts[x] - xs[b_]) % P_
                    M[si, x, a] = num * dinv % P_
        self.M = M
        self.Kidx = np.array(self.subsets, dtype=np.int64)

    def codewords(self, w):
        """values of all interpolants: array (S, n); distinct codewords deduplicated."""
        w = np.asarray(w, dtype=np.int64) % self.p
        wK = w[self.Kidx]                      # (S, k)
        # V[s, x] = sum_a M[s, x, a] * wK[s, a]  mod p, done with int64 safely (each product < 2^62)
        V = np.zeros((len(self.subsets), self.n), dtype=np.int64)
        for a in range(self.k):
            V = (V + (self.M[:, :, a] * wK[:, a:a + 1]) % self.p) % self.p
        Vu = np.unique(V, axis=0)
        return Vu

    def list_profile(self, w):
        Vu = self.codewords(w)
        w = np.asarray(w, dtype=np.int64) % self.p
        agree = (Vu == w[None, :])
        return Vu, agree

    def list_size(self, w, t):
        Vu, agree = self.list_profile(w)
        return int((agree.sum(axis=1) >= t).sum())

    def best_move(self, w, t, rng=None):
        """best single-coordinate change: returns (new_size, x, v)."""
        Vu, agree = self.list_profile(w)
        cnt = agree.sum(axis=1)
        best = (int((cnt >= t).sum()), None, None)
        order = list(range(self.n))
        if rng:
            rng.shuffle(order)
        for x in order:
            cx = cnt - agree[:, x]               # agreements excluding x
            base = int((cx >= t).sum())
            cand = Vu[cx == t - 1, x]
            if len(cand) == 0:
                val = base
                v = None
            else:
                vals, c = np.unique(cand, return_counts=True)
                i = int(np.argmax(c))
                val = base + int(c[i])
                v = int(vals[i])
            if val > best[0]:
                best = (val, x, v)
        return best

    def hill_climb(self, w, t, rng, max_steps=200, plateau=20):
        w = list(int(a) % self.p for a in w)
        cur = self.list_size(w, t)
        stall = 0
        for _ in range(max_steps):
            val, x, v = self.best_move(w, t, rng)
            if x is None or v is None:
                # plateau move: random coordinate to a random near-member value
                stall += 1
                if stall > plateau:
                    break
                Vu, agree = self.list_profile(w)
                cnt = agree.sum(axis=1)
                x = rng.randrange(self.n)
                cx = cnt - agree[:, x]
                cand = Vu[cx == t - 1, x]
                if len(cand):
                    w[x] = int(cand[rng.randrange(len(cand))])
                continue
            if val > cur:
                w[x] = v
                cur = val
                stall = 0
            else:
                stall += 1
                if stall > plateau:
                    break
                w[x] = v
        return cur, w

    # ---------- syndrome / apolar structure ----------
    def syndrome(self, w):
        N = self.n - self.k
        P_ = self.p
        return [sum(int(w[j]) * pow(self.pts[j], i, P_) for j in range(self.n)) % P_ for i in range(1, N + 1)]

    def kernel_mod_p(self, rows, ncols):
        """basis of the right kernel of a matrix (list of rows) over F_p"""
        P_ = self.p
        A = [list(r) for r in rows]
        piv_cols = []
        rr = 0
        for c in range(ncols):
            piv = None
            for i in range(rr, len(A)):
                if A[i][c] % P_:
                    piv = i
                    break
            if piv is None:
                continue
            A[rr], A[piv] = A[piv], A[rr]
            iv = pow(A[rr][c], P_ - 2, P_)
            A[rr] = [a * iv % P_ for a in A[rr]]
            for i in range(len(A)):
                if i != rr and A[i][c] % P_:
                    f = A[i][c]
                    A[i] = [(a - f * b) % P_ for a, b in zip(A[i], A[rr])]
            piv_cols.append(c)
            rr += 1
        free = [c for c in range(ncols) if c not in piv_cols]
        basis = []
        for f in free:
            v = [0] * ncols
            v[f] = 1
            for i, c in enumerate(piv_cols):
                v[c] = (-A[i][f]) % P_
            basis.append(v)
        return basis

    def apolar(self, w, r):
        """returns dict: d1, b, g1 (coeffs low->high, homogeneous length d1+1), roots info, gsplit"""
        s = self.syndrome(w)            # s_1..s_N
        N = len(s)
        P_ = self.p
        for d in range(0, N + 1):
            # E (deg <= d, homogeneous length d+1) with sum_i E_i s_{i+j} = 0, j = 1..N-d
            rows = [[s[i + j - 1] for i in range(d + 1)] for j in range(1, N - d + 1)]
            ker = self.kernel_mod_p(rows, d + 1) if rows else [[1 if i == 0 else 0 for i in range(d + 1)]]
            if ker:
                g = ker[0]
                break
        d1 = d
        # roots: multiplicity at 0 (low coefficients zero), at infinity (top coefficients zero), in mu_n
        a = 0
        while a <= d1 and g[a] == 0:
            a += 1
        c = 0
        while c <= d1 and g[d1 - c] == 0:
            c += 1
        core = g[a:d1 + 1 - c]            # polynomial with nonzero constant and leading coefficient
        # divide out roots in mu_n
        poly = core[:]
        groots = []
        for j, x in enumerate(self.pts):
            while len(poly) > 1:
                # synthetic division by (X - x)
                q = [0] * (len(poly) - 1)
                acc = 0
                for i in range(len(poly) - 1, 0, -1):
                    acc = (acc * x + poly[i]) % P_
                    q[i - 1] = acc
                rem = (acc * x + poly[0]) % P_
                if rem == 0:
                    groots.append(j)
                    poly = q
                else:
                    break
        gsplit = (len(poly) == 1)
        return {'d1': d1, 'b': d1 - r - 1, 'mult0': a, 'multinf': c, 'G_roots': groots,
                'G_split': gsplit, 'nonsplit_degree': len(poly) - 1, 'kernel_dim': len(ker)}
