#!/usr/bin/env python3
"""Lane 21 (swarm 2026-12-16): the [CS25] Theorem 3 pole line over F = F_{p^e} with the smooth
domain D = mu_n inside the base field F_p, checked exhaustively in small cases.

Line: u0_i = u_i/(x_i - a), u1_i = -1/(x_i - a), with u in F_p^n a base word and a in F \\ F_p.
Algebra (checked here by brute force, Part 1): u0 + lam*u1 = (u - lam)/(x - a) agrees on a set A
with a polynomial Q of degree < k  iff  u agrees on A with P = lam + (X - a)Q, deg P <= k,
P(a) = lam.  When |A| >= k+1 the interpolant P has coefficients in F_p.  Hence

    bad(lam) <=> lam = P(a) for some P in the base list  Lambda(RS[F_p, D, k+1], f, u),

so #bad scalars = #{P(a) : P in base list}.  u1 agrees with a degree-<k polynomial on at most k
sites, so for f < n-k every bad lam is a correlated-agreement (hence MCA) failure.

Part 1: exhaustive over all lam in F_{p^e} (direct closeness test over every agreement set) vs
        the base-list prediction, p swept, e = 2, 3, n = 8.
Part 2: n = 16, 32: the base word u is varied (random, best of T tries); we report the exact
        bad-scalar count, eps = bad/|F|, and the SAME construction in a prime field F_q with
        q ~ p^e (base field = whole field): there the list is the RS[F_q] list, much smaller.
        This is the small-case face of the production statement: at equal |F|, a base-field
        domain lets the base list (alphabet p) be exported to |F| as bad scalars.
"""
import itertools
import random
import sys

random.seed(20261217)


# ---------- prime field helpers ----------
def inv(a, p):
    return pow(a % p, p - 2, p)


def mu(n, p):
    # generator of mu_n in F_p
    for g in range(2, p):
        if pow(g, (p - 1) // 2, p) != 1:  # non-residue -> generator of 2-Sylow part when n | p-1 power of 2
            h = pow(g, (p - 1) // n, p)
            if pow(h, n // 2, p) != 1:
                return [pow(h, i, p) for i in range(n)]
    raise ValueError


def interp(xs, ys, p):
    """coefficients (low->high) of the interpolant of degree < len(xs)."""
    m = len(xs)
    coeffs = [0] * m
    for j in range(m):
        # basis poly l_j
        num = [1]
        den = 1
        for i in range(m):
            if i == j:
                continue
            num = [(c1 - xs[i] * c0) % p for c0, c1 in zip(num + [0], [0] + num)]
            den = den * (xs[j] - xs[i]) % p
        s = ys[j] * inv(den, p) % p
        for t in range(m):
            coeffs[t] = (coeffs[t] + s * num[t]) % p
    return coeffs


def peval(c, x, p):
    r = 0
    for co in reversed(c):
        r = (r * x + co) % p
    return r


def base_list(u, D, k1, f, p):
    """all P of degree < k1 over F_p agreeing with u on >= n-f sites."""
    n = len(D)
    found = set()
    for S in itertools.combinations(range(n), k1):
        c = tuple(interp([D[i] for i in S], [u[i] for i in S], p))
        if c in found:
            continue
        agree = sum(1 for i in range(n) if peval(c, D[i], p) == u[i])
        if agree >= n - f:
            found.add(c)
    return found


# ---------- extension field F_p[t]/(m(t)) ----------
class Ext:
    def __init__(self, p, e):
        self.p, self.e = p, e
        # find irreducible monic modulus of degree e (e <= 3: irreducible iff no root)
        for tail in itertools.product(range(p), repeat=e):
            m = list(tail) + [1]  # low->high, monic
            if m[0] == 0:
                continue
            if all(peval(m, x, p) != 0 for x in range(p)):
                self.m = m
                break

    def mul(self, a, b):
        p, e = self.p, self.e
        r = [0] * (2 * e - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] = (r[i + j] + x * y) % p
        for d in range(2 * e - 2, e - 1, -1):
            c = r[d]
            if c:
                r[d] = 0
                for t in range(e):
                    r[d - e + t] = (r[d - e + t] - c * self.m[t]) % p
        return tuple(r[:e])

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % self.p for x, y in zip(a, b))

    def const(self, c):
        return tuple([c % self.p] + [0] * (self.e - 1))

    def inv(self, a):
        q = self.p ** self.e
        r, b, k = self.const(1), a, q - 2
        while k:
            if k & 1:
                r = self.mul(r, b)
            b = self.mul(b, b)
            k >>= 1
        return r

    def elems(self):
        return itertools.product(range(self.p), repeat=self.e)

    def peval(self, c, x):  # c base coefficients
        r = self.const(0)
        for co in reversed(c):
            r = self.add(self.mul(r, x), self.const(co))
        return r


def close_over_ext(E, w, D, k, f):
    """is w (vector over E) within f errors of RS[E, D, k]? via all agreement sets of size n-f"""
    n = len(D)
    need = n - f
    for A in itertools.combinations(range(n), need):
        # interpolate on first k points of A, test the rest (Lagrange over E with base nodes)
        B = A[:k]
        ok = True
        for i in A[k:]:
            # value of interpolant at D[i]
            val = E.const(0)
            for j in B:
                num, den = 1, 1
                for l in B:
                    if l != j:
                        num = num * (D[i] - D[l]) % E.p
                        den = den * (D[j] - D[l]) % E.p
                val = E.add(val, E.mul(w[j], E.const(num * inv(den, E.p))))
            if val != w[i]:
                ok = False
                break
        if ok:
            return True
    return False


def part1():
    print("## Part 1: exhaustive check of the pole-line identity (all lam in F_{p^e})")
    for p in (17, 41, 73, 89, 97, 113):
        for e in (2, 3):
            if p ** e > 20000:
                continue
            n, k, f = 8, 2, 4
            D = mu(n, p)
            E = Ext(p, e)
            a = tuple([0, 1] + [0] * (e - 2))  # a = t, degree e over F_p
            # base word with a nonempty list: random word, retry until list >= 2
            for _ in range(200):
                u = [random.randrange(p) for _ in range(n)]
                L = base_list(u, D, k + 1, f, p)
                if len(L) >= 2:
                    break
            pred = {E.peval(c, a) for c in L}
            u0 = [E.mul(E.const(u[i]), E.inv(E.sub(E.const(D[i]), a))) for i in range(n)]
            u1 = [E.sub(E.const(0), E.inv(E.sub(E.const(D[i]), a))) for i in range(n)]
            bad = 0
            badset = set()
            for lam in E.elems():
                w = [E.add(u0[i], E.mul(lam, u1[i])) for i in range(n)]
                if close_over_ext(E, w, D, k, f):
                    bad += 1
                    badset.add(lam)
            far1 = not close_over_ext(E, u1, D, k, f)
            print(f"p={p:4d} e={e} |F|={p**e:6d} n={n} k={k} f={f}: base list={len(L)} "
                  f"predicted bad={len(pred)} exhaustive bad={bad} match={badset == pred} u1 far={far1}")


def part2():
    print("## Part 2: exact bad-scalar counts via the identity; extension (base-field domain) vs prime field")
    cases = [  # (n, p_base, e, q_prime) with n | p-1, n | q-1, q ~ p^e
        (16, 17, 2, 257), (16, 17, 3, 4801), (16, 97, 2, 9473), (16, 113, 2, 12721),
        (32, 97, 2, 9409 + 0), (32, 193, 2, 37249 + 0),
    ]
    for n, p, e, q in cases:
        # make q prime with n | q-1 near p^e
        from math import isqrt

        def isprime(x):
            return x > 1 and all(x % d for d in range(2, isqrt(x) + 1))
        q = p ** e - ((p ** e - 1) % n)
        while not isprime(q):
            q -= n
        D = mu(n, p)
        Dq = mu(n, q)
        E = Ext(p, e)
        a = tuple([0, 1] + [0] * (e - 2))
        for k, f in ((2, n // 2 + 2), (3, n // 2 + 2), (4, n - 4 - 2)):
            if f >= n - k:
                continue
            T = 60 if n == 16 else 15
            best_ext, best_pr = 0, 0
            for _ in range(T):
                u = [random.randrange(p) for _ in range(n)]
                L = base_list(u, D, k + 1, f, p)
                best_ext = max(best_ext, len({E.peval(c, a) for c in L}))
                uq = [random.randrange(q) for _ in range(n)]
                Lq = base_list(uq, Dq, k + 1, f, q)
                # prime field: a in F_q \\ D; P(a) distinct for distinct P unless P-P' vanishes at a
                aq = next(x for x in range(2, q) if x not in Dq)
                best_pr = max(best_pr, len({peval(c, aq, q) for c in Lq}))
            print(f"n={n:3d} k={k} f={f:2d} (delta={f/n:.3f}, cap={1-k/n:.3f}) | ext F_{p}^{e} |F|={p**e:6d}: "
                  f"bad={best_ext:5d} eps={best_ext/p**e:.4f} | prime F_{q} : bad={best_pr:4d} eps={best_pr/q:.5f}")
            sys.stdout.flush()


if __name__ == "__main__":
    part1()
    part2()
