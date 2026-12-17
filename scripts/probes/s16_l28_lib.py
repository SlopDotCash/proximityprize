"""Lane 28 (swarm 2026-12-16) toolkit: exact lists of RS[F_p, mu_n, k] for given words or centres,
and structure tests (rational type + anchors, pullback through x -> x^h, antipodal-free parts).

Pure Python (stdlib only).  Conventions follow surveys/2026-11-29-list-inverse-theorem.md:
centre functional Phi(X^i) = s_{i+1} = sum_x u(x) x^{i+1}, i < N = n - k; raw member T (|T| = e)
iff Phi(X^j Z_T) = 0 for j < r; list = distinct codewords at agreement >= k + r.
"""
from itertools import combinations
import random

def is_prime(m):
    if m < 2:
        return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % a == 0:
            return m == a
    d, s = m - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True

def primes_1_mod(n, lo, count):
    out = []
    q = lo - (lo % n) + 1
    while len(out) < count:
        if q > lo and is_prime(q):
            out.append(q)
        q += n
    return out

class Field:
    def __init__(self, n, p):
        assert (p - 1) % n == 0
        self.n, self.p = n, p
        g = 2
        while True:
            z = pow(g, (p - 1) // n, p)
            if pow(z, n // 2, p) != 1:
                break
            g += 1
        self.z = z
        self.G = [pow(z, i, p) for i in range(n)]
        self.idx = {x: i for i, x in enumerate(self.G)}

    def inv(self, a):
        return pow(a % self.p, self.p - 2, self.p)

    def locator(self, T):
        """coefficients low -> high of prod_{i in T} (X - G[i])"""
        p = self.p
        c = [1]
        for i in T:
            x = self.G[i]
            nc = [0] * (len(c) + 1)
            for j, a in enumerate(c):
                nc[j + 1] = (nc[j + 1] + a) % p
                nc[j] = (nc[j] - a * x) % p
            c = nc
        return c

    def interp_eval(self, A, w, x):
        """value at x of the interpolant of w on the index set A"""
        p = self.p
        tot = 0
        for a in A:
            num, den = 1, 1
            for b in A:
                if b != a:
                    num = num * (x - self.G[b]) % p
                    den = den * (self.G[a] - self.G[b]) % p
            tot = (tot + w[a] * num * self.inv(den)) % p
        return tot

    def codeword_on(self, K, w):
        """values on all of G of the interpolant of w on the k-set K"""
        return [w[x] if x in K else self.interp_eval(K, w, self.G[x]) for x in range(self.n)]

    def list_members(self, w, k, t):
        """distinct codewords with agreement >= t: returns list of (agreement set, values)"""
        out = []
        n = self.n
        for K in combinations(range(n), k):
            c = self.codeword_on(K, w)
            A = [x for x in range(n) if c[x] == w[x]]
            if len(A) >= t and tuple(A[:k]) == K:
                out.append((tuple(A), c))
        return out

    def syndrome(self, w, N):
        p = self.p
        return [sum(w[j] * pow(self.G[j], i, p) for j in range(self.n)) % p for i in range(1, N + 1)]

    def word_from_syndrome(self, s):
        """a word with the given syndrome s_1..s_N, supported on the first N sites"""
        N = len(s)
        p = self.p
        # solve sum_j w_j G_j^i = s_i, i=1..N, j < N
        A = [[pow(self.G[j], i, p) for j in range(N)] for i in range(1, N + 1)]
        x = solve(A, s, p)
        return x + [0] * (self.n - N)

def solve(A, b, p):
    m = len(A); ncol = len(A[0])
    M = [row[:] + [bb % p] for row, bb in zip(A, b)]
    piv = []; r = 0
    for c in range(ncol):
        pr = None
        for i in range(r, m):
            if M[i][c] % p:
                pr = i; break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        iv = pow(M[r][c], p - 2, p)
        M[r] = [v * iv % p for v in M[r]]
        for i in range(m):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * bv) % p for a, bv in zip(M[i], M[r])]
        piv.append(c); r += 1
    for i in range(r, m):
        if M[i][ncol] % p:
            return None
    x = [0] * ncol
    for i, c in enumerate(piv):
        x[c] = M[i][ncol]
    return x

def rank(A, p):
    M = [row[:] for row in A]
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        pr = None
        for i in range(r, len(M)):
            if M[i][c] % p:
                pr = i; break
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        iv = pow(M[r][c], p - 2, p)
        M[r] = [v * iv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * bv) % p for a, bv in zip(M[i], M[r])]
        r += 1
    return r

def anchor_representations(F, s, max_ac=6, max_j=6):
    """For each type (a, c), the minimal anchor sets J with
    Phi = sum_{i<a} alpha_i coeff_i + sum_{i<c} beta_i coeff_{N-1-i} + sum_{y in J} gamma_y ev_y.
    Equivalent: the middle segment u_m = s_{m+1}, a <= m <= N-1-c, is an exponential sum over J.
    Returns list of (a, c, j, [J...]) with the least j for that (a,c) (all minimal J listed, capped)."""
    p = F.p; N = len(s); n = F.n
    res = []
    for a in range(0, max_ac + 1):
        for c in range(0, max_ac + 1 - a):
            M = N - a - c
            if M <= 0:
                continue
            u = [s[m] for m in range(a, N - c)]          # s[m] = s_{m+1} = Phi(X^m)
            found = None
            for j in range(0, min(max_j, M - 1) + 1):
                sols = []
                for J in combinations(range(n), j):
                    cols = [[pow(F.G[y], m, p) for y in J] for m in range(a, N - c)]
                    if j == 0:
                        ok = all(v == 0 for v in u)
                    else:
                        A = [row + [uu] for row, uu in zip(cols, u)]
                        ok = rank(A, p) == rank(cols, p)
                    if ok:
                        sols.append(J)
                        if len(sols) > 40:
                            break
                if sols:
                    found = (a, c, j, sols)
                    break
            if found:
                res.append(found)
    res.sort(key=lambda z: (z[0] + z[1] + z[2], z[2]))
    return res

def antipodal_free(T, n):
    S = set(T)
    return tuple(sorted(x for x in S if (x + n // 2) % n not in S))
