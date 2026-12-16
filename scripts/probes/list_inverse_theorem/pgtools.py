#!/usr/bin/env python3
"""Exact toolkit for list decoding of RS[F_p, mu_n, k] (n = 2^nu small).

Conventions (match grand-challenge-theory.md section 2):
  * pts[j] = z^j, z of exact order n in F_p.
  * centre w : list of n values, w[j] = w(z^j).
  * syndrome s_m = sum_x w(x) x^m, m = 1..N (N = n - k); Phi(X^i) = s_{i+1}, i = 0..N-1.
  * a list member at agreement k + r is a minimal error set T, |T| <= e = N - r, with
    Phi(X^j Z_T) = 0 for 0 <= j <= N - 1 - |T|.
All arithmetic is exact modulo p (Python ints)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: pgtools.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from itertools import combinations
import random

P62 = 4611685941117976577      # 1 mod 2^32
P61 = 2305842979148922881      # 1 mod 2^32
P31 = 2013265921               # 15*2^27+1
P1 = (1 << 30) * ((1 << 128) + 192) + 1
P2 = (1 << 30) * (2 * (1 << 128) + 13) + 1


class Fld:
    def __init__(self, p, n):
        assert (p - 1) % n == 0
        self.p, self.n = p, n
        g = 2
        while True:
            z = pow(g, (p - 1) // n, p)
            if pow(z, n // 2, p) != 1:
                break
            g += 1
        self.z = z
        self.pts = [pow(z, j, p) for j in range(n)]
        self.idx = {v: j for j, v in enumerate(self.pts)}

    def inv(self, a):
        return pow(a % self.p, self.p - 2, self.p)

    def locator(self, S):
        """monic prod_{j in S}(X - z^j), coefficients low -> high"""
        p = self.p
        c = [1]
        for j in S:
            r = self.pts[j]
            nc = [0] * (len(c) + 1)
            for i, a in enumerate(c):
                nc[i + 1] = (nc[i + 1] + a) % p
                nc[i] = (nc[i] - r * a) % p
            c = nc
        return c

    def evalp(self, c, x):
        p = self.p
        r = 0
        for a in reversed(c):
            r = (r * x + a) % p
        return r

    def syndrome(self, w, k):
        p, n = self.p, self.n
        N = n - k
        return [sum(w[j] * pow(self.pts[j], m, p) for j in range(n)) % p for m in range(1, N + 1)]

    def phi_from_w(self, w, k):
        """Phi as coefficient list: Phi[i] = Phi(X^i) = s_{i+1}, i = 0..N-1"""
        return self.syndrome(w, k)

    def w_from_phi(self, phi, k):
        """a centre with the given syndrome functional (unique modulo the code).
        Phi(X^i) = sum_x w(x) x^{i+1}; take w = sum_m c_m x^{-m} with c chosen: sum_x x^{i+1-m} = n [m = i+1]."""
        p, n = self.p, self.n
        ninv = self.inv(n)
        N = len(phi)
        w = []
        for j in range(n):
            x = self.pts[j]
            v = 0
            for i in range(N):
                v = (v + phi[i] * pow(x, n - (i + 1), p)) % p
            w.append(v * ninv % p)
        return w


def exact_list(F, phi, k, r, return_sets=False):
    """All minimal error sets T with |T| <= e = N - r and Phi vanishing on Z_T * F[X]_{<= N-1-|T|}."""
    p, n = F.p, F.n
    N = n - k
    e = N - r
    good = {}
    members = []
    # enumerate by increasing size so minimality can be tested
    for size in range(0, e + 1):
        for T in combinations(range(n), size):
            Z = F.locator(T)
            ok = True
            for j in range(0, N - size):
                acc = 0
                for i, a in enumerate(Z):
                    acc += a * phi[i + j]
                if acc % p:
                    ok = False
                    break
            if ok:
                # minimal?  T is minimal iff no proper subset is good; enough to test T minus one point
                minimal = True
                for x in T:
                    sub = tuple(y for y in T if y != x)
                    if sub in good:
                        minimal = False
                        break
                good[T] = True
                if minimal:
                    members.append(T)
    if return_sets:
        return members
    return len(members)


def hankel_kernel(F, phi, d):
    """kernel of the (N-d) x (d+1) Hankel matrix [Phi(X^{i+j})], j = 0..N-1-d, i = 0..d, mod p.
    Returns a basis (list of coefficient vectors of length d+1)."""
    p = F.p
    N = len(phi)
    rows = [[phi[i + j] % p for i in range(d + 1)] for j in range(N - d)]
    return nullspace(rows, d + 1, p)


def nullspace(rows, ncols, p):
    M = [list(r) for r in rows]
    piv_cols = []
    rr = 0
    for c in range(ncols):
        pr = None
        for i in range(rr, len(M)):
            if M[i][c] % p:
                pr = i
                break
        if pr is None:
            continue
        M[rr], M[pr] = M[pr], M[rr]
        iv = pow(M[rr][c], p - 2, p)
        M[rr] = [a * iv % p for a in M[rr]]
        for i in range(len(M)):
            if i != rr and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rr])]
        piv_cols.append(c)
        rr += 1
        if rr == len(M):
            break
    free = [c for c in range(ncols) if c not in piv_cols]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = (-M[i][fc]) % p
        basis.append(v)
    return basis


def rank_mod(rows, ncols, p):
    return ncols - len(nullspace(rows, ncols, p)) if rows else 0


def apolar(F, phi):
    """d_1 and g_1 (binary form as coefficient list of length d_1+1, index i <-> X^i Y^{d_1-i}).
    d_1 = least d with nontrivial Hankel kernel."""
    N = len(phi)
    for d in range(0, N + 1):
        if N - d <= 0:
            # every form of degree >= N is apolar
            return d, None
        ker = hankel_kernel(F, phi, d)
        if ker:
            return d, ker[0] if len(ker) == 1 else ker
    return None, None


def form_roots(F, g):
    """multiplicity of 0 (lowest nonzero index), of infinity (d - highest nonzero index),
    and the roots of the affine part inside G (index list, with multiplicity 1 assumed tested)."""
    p = F.p
    d = len(g) - 1
    lo = next(i for i, a in enumerate(g) if a % p)
    hi = max(i for i, a in enumerate(g) if a % p)
    aff = g[lo:hi + 1]
    groots = []
    for j, x in enumerate(F.pts):
        if F.evalp(aff, x) == 0:
            groots.append(j)
    return lo, d - hi, groots, hi - lo


def structure(F, phi, k, r):
    """(d_1, b, mult0, multinf, G-roots of g_1, remaining degree) for the syndrome functional."""
    N = len(phi)
    d1, g1 = apolar(F, phi)
    if g1 is None or (isinstance(g1, list) and g1 and isinstance(g1[0], list)):
        return dict(d1=d1, b=d1 - r - 1, note="kernel dim > 1 at d1 (d1 = d2)")
    m0, minf, gr, affdeg = form_roots(F, g1)
    rest = affdeg - len(gr)
    return dict(d1=d1, b=d1 - r - 1, mult0=m0, multinf=minf, groots=gr, other_deg=rest)


if __name__ == "__main__":
    # self-test: product class on mu_16, rate 1/2, agreement 9
    F = Fld(P62, 16)
    k = 8
    phi = [0] * 8
    phi[0] = 1
    phi[7] = 1
    L = exact_list(F, phi, k, 1)
    print("product centre mu16 k=8 r=1 list:", L, structure(F, phi, k, 1))
