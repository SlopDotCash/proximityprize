"""Referee library for the transfer-wall verdict (independent of the reports' code).

Exact arithmetic only:
  * F_p polynomials as lists of ints, lowest degree first;
  * Z[zeta_n] (n a power of two) as integer vectors of length m = n/2 in the power basis of
    Z[x]/(x^m + 1);  zeta^e  <->  +x^e (e < m) or -x^(e-m);
  * norms via the Bareiss determinant of the multiplication matrix.
"""
from itertools import combinations


# ---------------------------------------------------------------- primes, orders
def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def order_mod(g, n, p):
    """multiplicative order of g mod p, assuming it divides n (n a power of 2)."""
    if pow(g, n, p) != 1:
        return None
    o = n
    while o % 2 == 0 and pow(g, o // 2, p) == 1:
        o //= 2
    return o


def element_of_order(n, p):
    for h in range(2, p):
        x = pow(h, (p - 1) // n, p)
        if order_mod(x, n, p) == n:
            return x
    raise ValueError


# ---------------------------------------------------------------- F_p polynomials
def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def from_roots(roots, p):
    poly = [1]
    for r in roots:
        new = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            new[k + 1] = (new[k + 1] + c) % p
            new[k] = (new[k] - r * c) % p
        poly = new
    return poly


def peval(a, x, p):
    v = 0
    for c in reversed(a):
        v = (v * x + c) % p
    return v


def pderiv(a, p):
    return [(i * a[i]) % p for i in range(1, len(a))] or [0]


def psub(a, b, p):
    L = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(L)]


def padd(a, b, p):
    L = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(L)]


def pscale(a, c, p):
    return [(c * x) % p for x in a]


def pdeg(a):
    for i in range(len(a) - 1, -1, -1):
        if a[i] % 1 != 0 or a[i] != 0:
            return i
    return -1


def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pencil_alpha(ZA, ZB, ZC, p):
    """If Z_C = alpha Z_A + (1 - alpha) Z_B in F_p[X] return alpha, else None."""
    U = psub(ZA, ZB, p)
    V = psub(ZC, ZB, p)
    i0 = next((i for i, c in enumerate(U) if c), None)
    if i0 is None:
        return None
    al = V[i0] * pow(U[i0], p - 2, p) % p
    for u, v in zip(U, V):
        if (v - al * u) % p:
            return None
    return al


def is_pencil_exps(A, B, C, g, p):
    ZA = from_roots([pow(g, a, p) for a in A], p)
    ZB = from_roots([pow(g, a, p) for a in B], p)
    ZC = from_roots([pow(g, a, p) for a in C], p)
    return pencil_alpha(ZA, ZB, ZC, p)


# ---------------------------------------------------------------- Z[zeta_n]
class Cyc:
    """Z[zeta_n] = Z[x]/(x^m + 1), m = n/2, n a power of two."""

    def __init__(self, n):
        self.n = n
        self.m = n // 2

    def zero(self):
        return [0] * self.m

    def one(self):
        v = [0] * self.m
        v[0] = 1
        return v

    def root(self, e):
        e %= self.n
        v = [0] * self.m
        if e < self.m:
            v[e] = 1
        else:
            v[e - self.m] = -1
        return v

    def add(self, a, b):
        return [x + y for x, y in zip(a, b)]

    def sub(self, a, b):
        return [x - y for x, y in zip(a, b)]

    def neg(self, a):
        return [-x for x in a]

    def scal(self, a, c):
        return [c * x for x in a]

    def mul(self, a, b):
        m = self.m
        r = [0] * m
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        k = i + j
                        if k < m:
                            r[k] += x * y
                        else:
                            r[k - m] -= x * y
        return r

    def mul_root(self, a, e):
        """a * zeta^e (a signed rotation)."""
        e %= self.n
        m = self.m
        r = [0] * m
        for i, x in enumerate(a):
            if x:
                k = i + e
                s = 1
                k %= self.n
                if k >= m:
                    k -= m
                    s = -1
                r[k] += s * x
        return r

    def is_zero(self, a):
        return not any(a)

    def sigma(self, a, k):
        """Galois automorphism zeta -> zeta^k (k odd)."""
        r = [0] * self.m
        for i, x in enumerate(a):
            if x:
                r = self.add(r, self.scal(self.root(i * k), x))
        return r

    def ev(self, a, h, p):
        """image under zeta -> h in F_p (h of order n)."""
        v = 0
        hp = 1
        for x in a:
            v = (v + x * hp) % p
            hp = hp * h % p
        return v

    def pi(self, S, j=1):
        r = [0] * self.m
        for s in S:
            r = self.add(r, self.root(j * s))
        return r

    def locator(self, S):
        """monic prod_{s in S} (X - zeta^s): list of Cyc elements, lowest degree first."""
        poly = [self.one()]
        for s in S:
            z = self.root(s)
            new = [self.zero() for _ in range(len(poly) + 1)]
            for k, c in enumerate(poly):
                new[k + 1] = self.add(new[k + 1], c)
                new[k] = self.sub(new[k], self.mul(z, c))
            poly = new
        return poly

    def elem_sym(self, S):
        """e_0..e_d of {zeta^s : s in S}."""
        L = self.locator(S)
        d = len(S)
        # L = sum_i (-1)^i e_i X^{d-i}
        return [self.scal(L[d - i], (-1) ** i) for i in range(d + 1)]

    def norm(self, a):
        """N_{Q(zeta)/Q}(a) = det of multiplication matrix (Bareiss, exact)."""
        m = self.m
        M = []
        col = list(a)
        # rows: a * x^i
        cur = list(a)
        for i in range(m):
            M.append(list(cur))
            # multiply by x
            nxt = [0] * m
            for k in range(m):
                if k + 1 < m:
                    nxt[k + 1] += cur[k]
                else:
                    nxt[0] -= cur[k]
            cur = nxt
        return bareiss_det(M)

    def energy(self, a):
        return sum(x * x for x in a)


def bareiss_det(M):
    M = [list(r) for r in M]
    n = len(M)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def char0_dependent(cy, A, B, C):
    """exact test: are the monic locators of zeta^A, zeta^B, zeta^C dependent over Q(zeta_n)?"""
    LA, LB, LC = cy.locator(A), cy.locator(B), cy.locator(C)
    U = [cy.sub(x, y) for x, y in zip(LA, LB)]
    V = [cy.sub(x, y) for x, y in zip(LC, LB)]
    i0 = next((i for i, c in enumerate(U) if any(c)), None)
    if i0 is None:
        return None
    for j in range(len(U)):
        if not cy.is_zero(cy.sub(cy.mul(U[i0], V[j]), cy.mul(U[j], V[i0]))):
            return False
    return True


def vp(N, p):
    if N == 0:
        return None
    N = abs(N)
    v = 0
    while N % p == 0:
        N //= p
        v += 1
    return v


def factor_small(N, bound=10 ** 6):
    N = abs(N)
    f = {}
    q = 2
    while q * q <= N and q < bound:
        while N % q == 0:
            f[q] = f.get(q, 0) + 1
            N //= q
        q += 1
    if N > 1:
        f[N] = f.get(N, 0) + 1
    return f
