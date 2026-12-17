#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 14 -- Kopparty-Tamo (arXiv 2603.24788) coset graph, exact checks.

What this probe verifies (needs numpy; run: python3 scripts/probes/s16_l14_kt_coset_graph.py)

PART A (the paper's own setting, toy sizes).  F = GF(p^D), G = roots of X^(p^m)+X^p+X
  (an F_p-subspace, |G| = p^m), H = F_{p^m}^x, A = <G,H> = S x| H.  We build the bipartite
  coset graph B(G,H) on A/G and A/H edge by edge from the group law, take the singular
  values of its normalised biadjacency matrix, and compare with
     (13)  sigma_2^2 = max_{a not in S^perp} Pr_{h in H}[ h^{-1} a in G^perp ]
  and with Theorem 4.8's bound 1/p + 1/(p^m-1).  This checks Sections 3.1-3.3 of the paper:
  although A is non-commutative, the whole spectrum is given by ADDITIVE characters of S.

PART B (prime-field analogue, the repo's object).  Over F_p (p prime) the only additive
  subgroups are 0 and F_p, so the K-T translation subgroup G degenerates; the walk operator
  (12) still makes sense for any finite translation set T:
        (W f)(s) = E_{g in T, h in H} f(s + h^{-1} g),         H = mu_n.
  Its eigenvalue at the additive character a is  Lambda_T(a)/(|T| n),
        Lambda_T(a) = sum_{g in T} eta_{a g},     eta_b = sum_{h in mu_n} e_p(b h).
  For T = {0,1}:  Lambda(a) = n + eta_a  (the lazy Cayley graph Cay(F_p, mu_n)), so a bound
  on sigma_2 of the two-point coset walk IS a Gauss-period bound and conversely.
  For T = {0..L-1}:  Lambda is a Dirichlet-kernel average of periods = arc occupancy of the
  dilate a*mu_n at arc length ~ p/L.  We sweep p from n^2 to n^4 and tabulate
  M = max|eta|, the Gauss bound sqrt(p) used by K-T Lemma 5.7 (vacuous for n < sqrt p),
  and sigma_2^2(L) against the K-T Prop. 3.3 analogue (n + (L-1) M)/(L n).

PART C (trace method = relation count, exact integers).
        sum_a Lambda_T(a)^k = p * #{(g_i,h_i)_{i<=k} : sum_i h_i^{-1} g_i = 0},
  and for T = {0,1} the right side is the binomial transform of the plain zero-sum counts
  Z_j = #{h in mu_n^j : h_1+...+h_j = 0}  (the repo's moment ladder).
"""
import itertools
import math
import sys

import numpy as np


# ----------------------------------------------------------------------------- GF(p0^D)
class GF:
    def __init__(self, p0, D):
        self.p0, self.D, self.q = p0, D, p0 ** D
        q = self.q
        self.dig = np.zeros((q, D), dtype=np.int64)
        x = np.arange(q)
        for i in range(D):
            self.dig[:, i] = x % p0
            x = x // p0
        self.w = p0 ** np.arange(D)
        self._tables()

    def enc(self, d):
        return int((np.asarray(d) % self.p0) @ self.w)

    def add(self, a, b):
        return int(((self.dig[a] + self.dig[b]) % self.p0) @ self.w)

    def neg(self, a):
        return int(((-self.dig[a]) % self.p0) @ self.w)

    def _tables(self):
        p0, D, q = self.p0, self.D, self.q
        for tail in itertools.product(range(p0), repeat=D):
            if tail[0] == 0:
                continue
            # modulus x^D = -(tail[0] + tail[1] x + ...)
            red = [(-t) % p0 for t in tail]
            exp = [0] * (q - 1)
            cur = [1] + [0] * (D - 1)
            seen = set()
            ok = True
            for k in range(q - 1):
                e = sum(c * p0 ** i for i, c in enumerate(cur))
                if e in seen:
                    ok = False
                    break
                seen.add(e)
                exp[k] = e
                top = cur[-1]
                cur = [0] + cur[:-1]
                cur = [(c + top * r) % p0 for c, r in zip(cur, red)]
            if ok and len(seen) == q - 1:
                self.exp = exp
                self.log = {e: k for k, e in enumerate(exp)}
                return
        raise RuntimeError("no primitive polynomial")

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % (self.q - 1)]

    def inv(self, a):
        return self.exp[(-self.log[a]) % (self.q - 1)]

    def pw(self, a, e):
        if a == 0:
            return 0
        return self.exp[(self.log[a] * e) % (self.q - 1)]


def part_a(p0, ell, m, D):
    """K-T instantiation I with p = p0^ell, G = roots of X^(p^m)+X^p+X, H = F_{p^m}^x in GF(p0^D)."""
    F = GF(p0, D)
    q, p = F.q, p0 ** ell
    G = [x for x in range(q) if F.add(F.add(F.pw(x, p ** m), F.pw(x, p)), x) == 0]
    assert len(G) == p ** m, (len(G), p ** m)
    H = [x for x in range(1, q) if F.pw(x, p ** m - 1) == 1]
    assert len(H) == p ** m - 1
    # S = additive span of H*G
    S = {0}
    frontier = [F.mul(h, g) for h in H for g in G]
    gens = sorted(set(frontier))
    changed = True
    while changed:
        changed = False
        for g in gens:
            new = {F.add(s, g) for s in S} - S
            if new:
                S |= new
                changed = True
    S = sorted(S)
    sidx = {s: i for i, s in enumerate(S)}
    nA = len(S) * len(H)
    # group A = {(s,h)}: x -> h x + s, product (s1,h1)(s2,h2) = (s1 + h1 s2, h1 h2)
    # right cosets: G(s,h) = {(g+s,h)};  H(s,h) = {(h' s, h' h)} -> representative (h^{-1} s, 1)
    Gset = set(G)
    lidx = {}

    def left_id(s, h):
        # canonical representative of s + G: minimal element
        key = (min(F.add(s, g) for g in G), h)
        if key not in lidx:
            lidx[key] = len(lidx)
        return lidx[key]

    B = np.zeros((nA // len(G), len(S)))
    for s in S:
        for h in H:
            li = left_id(s, h)
            ri = sidx[F.mul(F.inv(h), s)]
            B[li, ri] += 1.0
    assert len(lidx) == nA // len(G)
    T = B / math.sqrt(len(G) * len(H))
    sv = np.linalg.svd(T, compute_uv=False)
    sv = np.sort(sv)[::-1]

    # formula (13): Pr_h[h^{-1} a in G^perp], a ranging over F / S^perp
    def tr(x):  # relative trace F -> F_p
        acc, y = 0, x
        for _ in range(D // ell):
            acc = F.add(acc, y)
            y = F.pw(y, p)
        return acc

    Gperp = {a for a in range(q) if all(tr(F.mul(a, g)) == 0 for g in G)}
    Sperp = {a for a in range(q) if all(tr(F.mul(a, s)) == 0 for s in S)}
    lam = {}
    for a in range(q):
        if a in Sperp:
            continue
        cnt = sum(1 for h in H if F.mul(F.inv(h), a) in Gperp)
        lam[a] = cnt / len(H)
    lam2 = max(lam.values())
    bound = 1.0 / p + 1.0 / (p ** m - 1)
    # walk operator (12) on S, eigenvalues
    W = np.zeros((len(S), len(S)))
    for s in S:
        for h in H:
            hi = F.inv(h)
            for g in G:
                W[sidx[s], sidx[F.add(s, F.mul(hi, g))]] += 1.0
    W /= len(G) * len(H)
    ev = np.sort(np.linalg.eigvalsh((W + W.T) / 2))[::-1]
    print(f"A: p={p} (p0={p0}) m={m} F=GF({p0}^{D}) |G|={len(G)} |H|={len(H)} |S|={len(S)} |A|={nA}")
    print(f"   sigma_1={sv[0]:.9f} sigma_2^2(svd of B)={sv[1]**2:.9f}  lambda_2(walk (12))={ev[1]:.9f}"
          f"  formula(13)={lam2:.9f}  Thm4.8 bound={bound:.9f}")
    ok = abs(sv[0] - 1) < 1e-9 and abs(sv[1] ** 2 - lam2) < 1e-9 and abs(ev[1] - lam2) < 1e-9 \
        and lam2 <= bound + 1e-12
    # multiset of nonzero squared singular values == multiset of walk eigenvalues
    k = min(len(sv), len(ev))
    spec_ok = np.allclose(np.sort(sv[:k] ** 2), np.sort(ev[:k]), atol=1e-8)
    print(f"   checks: svd^2 == walk spectrum: {spec_ok};  (13) exact: {ok}")
    return ok and spec_ok


# ----------------------------------------------------------------------------- prime fields
def is_prime(N):
    if N < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if N % q == 0:
            return N == q
    d, s = N - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, N)
        if x in (1, N - 1):
            continue
        for _ in range(s - 1):
            x = x * x % N
            if x == N - 1:
                break
        else:
            return False
    return True


def first_prime(n, lo):
    p = lo - lo % n + 1
    while p <= lo or not is_prime(p):
        p += n
    return p


def subgroup(n, p):
    for c in range(2, p):
        z = pow(c, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:  # n a power of two: order exactly n
            break
    H, x = [], 1
    for _ in range(n):
        H.append(x)
        x = x * z % p
    assert x == 1 and len(set(H)) == n
    return np.array(H, dtype=np.int64)


def nu_of(H, T, p):
    """nu(x) = #{(g,h) : h*g = x}; H is inverse-closed so this is the law of h^{-1} g."""
    nu = np.zeros(p, dtype=np.int64)
    for g in T:
        np.add.at(nu, (H * (g % p)) % p, 1)
    return nu


def part_b_small():
    ok = True
    for (n, p, T) in [(8, 73, [0, 1]), (8, 97, [0, 1, 2, 3]), (16, 193, [0, 1]),
                      (16, 257, list(range(8))), (16, 1297, [0, 1]), (32, 1153, list(range(5)))]:
        H = subgroup(n, p)
        nu = nu_of(H, T, p)
        idx = (np.arange(p)[:, None] - np.arange(p)[None, :]) % p
        W = nu[idx].astype(float) / (len(T) * n)        # W[s,s'] = nu(s - s')/(|T| n)
        ev = np.sort(np.linalg.eigvals(W).real)[::-1]
        ind = np.zeros(p)
        ind[H] = 1
        eta = np.fft.fft(ind)                            # eta_a (real up to rounding: -1 in H)
        Lam = np.zeros(p, dtype=complex)
        for g in T:
            Lam += eta[(np.arange(p) * g) % p]
        pred = np.sort((Lam / (len(T) * n)).real)[::-1]
        good = bool(np.allclose(ev, pred, atol=1e-8) and np.abs(Lam.imag).max() < 1e-6)
        if T == [0, 1]:
            good = good and np.allclose(Lam, n + eta, atol=1e-8)
        ok = ok and good
        print(f"B1: n={n} p={p} T={T if len(T) <= 4 else 'range(%d)' % len(T)}: "
              f"spectrum of walk == {{Lambda_T(a)/(|T|n)}}: {good}")
    return ok


def part_b_sweep(ns, betas, pmax):
    print("B2: columns: n p beta | M/sqrt(n) M/n  Gauss sqrt(p)/n | for L: sigma2^2(L) [KT-bound (n+(L-1)M)/(Ln)] arc=max_a #(a*H in |x|<=p/L)/n")
    ok = True
    for n in ns:
        for beta in betas:
            lo = int(round(n ** beta))
            if lo > pmax:
                continue
            p = first_prime(n, lo)
            H = subgroup(n, p)
            ind = np.zeros(p)
            ind[H] = 1
            eta = np.fft.fft(ind).real
            M = np.abs(eta[1:]).max()
            Mplus = eta[1:].max()
            row = f"  {n:4d} {p:9d} {math.log(p)/math.log(n):4.2f} | {M/math.sqrt(n):6.3f} {M/n:6.4f} {math.sqrt(p)/n:8.3f} |"
            rootp = int(math.isqrt(p)) + 1
            for L in (2, 16, 256, rootp, 4 * rootp):
                if L >= p:
                    continue
                nu = nu_of(H, range(L), p)
                Lam = np.fft.fft(nu.astype(float))
                s2 = np.abs(Lam[1:]).max() / (L * n)
                kt = (n + (L - 1) * M) / (L * n)
                if s2 > kt + 1e-9:
                    ok = False
                if L == 2 and abs(s2 - max(abs(n + Mplus), abs(n + eta[1:].min())) / (2 * n)) > 1e-9:
                    ok = False
                # arc occupancy at radius p/L of the worst dilate (coset representatives suffice;
                # computed exactly by scanning a = 1..p-1 is O(p n): do it only for moderate p)
                arc = ""
                if p * n <= 3_000_000_00:
                    R = p // L
                    best = 0
                    step = max(1, (p - 1) // 200000)       # all a when p <= 2e5, else a sample (lower bound)
                    a = np.arange(1, p, step, dtype=np.int64)
                    cnt = np.zeros(len(a), dtype=np.int64)
                    for h in H:
                        r = (a * int(h)) % p
                        cnt += (np.minimum(r, p - r) <= R)
                    best = cnt.max()
                    arc = f" arc{'' if step == 1 else '>='}{best/n:.3f}"
                row += f" L={L}: {s2:.4f} [{kt:.4f}]{arc};"
            print(row)
    return ok


def part_c():
    ok = True
    for (n, p, T) in [(8, 73, [0, 1]), (8, 97, [0, 1, 2]), (16, 193, [0, 1]), (16, 257, [0, 1]),
                      (16, 1297, [0, 1]), (32, 1153, [0, 1])]:
        H = subgroup(n, p)
        nu = [int(v) for v in nu_of(H, T, p)]
        ind = [0] * p
        for h in H:
            ind[int(h)] = 1

        def conv(a, b):
            c = [0] * p
            for i, ai in enumerate(a):
                if ai:
                    for j, bj in enumerate(b):
                        if bj:
                            c[(i + j) % p] += ai * bj
            return c

        indf = np.zeros(p)
        indf[H] = 1
        eta = np.fft.fft(indf)
        Lam = np.zeros(p, dtype=complex)
        for g in T:
            Lam += eta[(np.arange(p) * g) % p]
        pw_nu, pw_h = nu[:], ind[:]
        Z = {0: 1, 1: pw_h[0]}
        line = []
        for k in range(1, 5):
            if k > 1:
                pw_nu = conv(pw_nu, nu)
                pw_h = conv(pw_h, ind)
                Z[k] = pw_h[0]
            Nk = pw_nu[0]                                   # exact relation count
            tr = (Lam ** k).sum()
            good = abs(tr.real - p * Nk) < 1e-6 * max(1.0, p * Nk) and abs(tr.imag) < 1e-3
            if T == [0, 1]:
                binom = sum(math.comb(k, j) * n ** (k - j) * Z[j] for j in range(k + 1))
                good = good and (binom == Nk)
            ok = ok and good
            line.append(f"k={k}: N_k={Nk} Z_k={Z[k]} {'ok' if good else 'FAIL'}")
        print(f"C: n={n} p={p} T={T}: " + "; ".join(line))
    return ok


if __name__ == "__main__":
    okA = part_a(2, 1, 2, 6) and part_a(3, 1, 2, 6) and part_a(2, 2, 2, 12)
    okB1 = part_b_small()
    okC = part_c()
    okB2 = part_b_sweep((16, 32, 64), (2.0, 2.5, 3.0, 3.5, 4.0), 2 ** 24 + 2 ** 20)
    print(f"SUMMARY: A {okA}  B1 {okB1}  B2(K-T bound respected, L=2 identity) {okB2}  C {okC}")
    sys.exit(0 if (okA and okB1 and okB2 and okC) else 1)
