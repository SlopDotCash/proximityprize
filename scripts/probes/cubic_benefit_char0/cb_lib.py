"""Shared exact-arithmetic helpers for the cubic-benefit (CBB) characteristic-zero study.

Conventions
-----------
* n = 2^nu, points of mu_n are exponents i in Z/n  (point zeta^i, resp. g^i in F_p).
* A configuration at degree m is a triple (S1, S2, S3) of pairwise disjoint exponent sets.
  It is VALID over a field K containing mu_n if there are P, Q in K[X] of degree <= m with
  P | S1 = 0, Q | S2 = 0, (P - Q) | S3 = 0 and P, Q, P - Q not all ... (nondegenerate).
  Linear-algebra form: unknown vector (P_0..P_m, Q_0..Q_m); rows
      x in S1 : (x^i | 0),  x in S2 : (0 | x^i),  x in S3 : (x^i | -x^i).
  Valid  <=>  rank < 2m + 2.
* Characteristic-zero test (rigorous):  every maximal minor D of the row matrix lies in
  Z[zeta_n]; its complex embeddings are bounded by Hadamard's bound H, hence so are its
  power-basis coordinates.  If for a prime p > 2H, p = 1 mod n, the rank is < 2m+2 at ALL
  n/2 Galois conjugates (rows built with g^{t i}, t odd), then every minor lies in all primes
  above p, i.e. in p Z[zeta], hence is 0.  Conversely a nonzero minor at one conjugate
  certifies rank 2m+2 in characteristic 0.
"""
from math import isqrt, comb
import random

# ----------------------------------------------------------------------------------------
# primes and roots of unity
# ----------------------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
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


def prime_1_mod(n, lo):
    """least prime p >= lo with p = 1 mod n"""
    p = ((lo - 1) // n + 1) * n + 1
    while not is_probable_prime(p):
        p += n
    return p


def primitive_nth_root(n, p):
    """an element of exact order n in F_p (n a power of two dividing p-1)"""
    assert (p - 1) % n == 0
    for a in range(2, 10000):
        g = pow(a, (p - 1) // n, p)
        if pow(g, n // 2, p) != 1:
            return g
    raise ValueError


# word-size primes = 1 mod 2^26 (fast search primes)
P1 = 2013265921   # 15*2^27+1
P2 = 469762049    # 7*2^26+1
P3 = 998244353    # 119*2^23+1

# ----------------------------------------------------------------------------------------
# F_p linear algebra
# ----------------------------------------------------------------------------------------

def rank_mod(rows, p):
    """rank of a list of row vectors over F_p (rows are copied)"""
    M = [list(r) for r in rows]
    if not M:
        return 0
    ncol = len(M[0])
    rk = 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(M)):
            if M[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        rowk = [(v * inv) % p for v in M[rk]]
        M[rk] = rowk
        for i in range(len(M)):
            if i != rk and M[i][c] % p:
                f = M[i][c]
                Mi = M[i]
                M[i] = [(a - f * b) % p for a, b in zip(Mi, rowk)]
        rk += 1
        if rk == len(M):
            break
    return rk


def kernel_mod(rows, ncol, p):
    """basis of the right kernel {v : row . v = 0} over F_p"""
    M = [list(r) for r in rows]
    pivcols = []
    rk = 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(M)):
            if M[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(v * inv) % p for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % p:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        pivcols.append(c)
        rk += 1
        if rk == len(M):
            break
    free = [c for c in range(ncol) if c not in pivcols]
    basis = []
    for fc in free:
        v = [0] * ncol
        v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-M[i][fc]) % p
        basis.append(v)
    return basis


# ----------------------------------------------------------------------------------------
# configurations
# ----------------------------------------------------------------------------------------

def config_rows(S1, S2, S3, m, n, g, p, t=1):
    """rows of the linear system for configuration (S1,S2,S3) at degree m, embedding zeta -> g^t"""
    rows = []
    for (S, kind) in ((S1, 0), (S2, 1), (S3, 2)):
        for i in S:
            x = pow(g, (t * i) % n, p)
            pw = [1] * (m + 1)
            for j in range(1, m + 1):
                pw[j] = pw[j - 1] * x % p
            if kind == 0:
                rows.append(pw + [0] * (m + 1))
            elif kind == 1:
                rows.append([0] * (m + 1) + pw)
            else:
                rows.append(pw + [(-v) % p for v in pw])
    return rows


def hadamard_bound(S1, S2, S3, m):
    """upper bound for |sigma(minor)| of any maximal (2m+2) minor, all complex embeddings"""
    # row norms: sqrt(m+1) for S1,S2 rows, sqrt(2(m+1)) for S3 rows; take the 2m+2 largest
    norms2 = sorted([m + 1] * (len(S1) + len(S2)) + [2 * (m + 1)] * len(S3), reverse=True)
    sq = 1
    for v in norms2[:2 * m + 2]:
        sq *= v
    return isqrt(sq) + 1


_big_prime_cache = {}


def big_prime_for(n, bound):
    key = (n, bound.bit_length())
    if key not in _big_prime_cache:
        p = prime_1_mod(n, 2 * bound + 1)
        _big_prime_cache[key] = (p, primitive_nth_root(n, p))
    return _big_prime_cache[key]


def char0_rank(S1, S2, S3, m, n):
    """exact rank over Q(zeta_n) of the configuration matrix (rigorous, see module doc).
    Returns the characteristic-zero rank = max over all conjugates of the rank mod a prime
    p > 2H (equality: if all conjugates have rank <= R then all (R+1)-minors vanish; we only
    use this with R+1 = number of columns, but the max-rank statement holds in general by
    applying the same argument to every (R+1)-minor)."""
    H = hadamard_bound(S1, S2, S3, m)
    p, g = big_prime_for(n, H)
    best = 0
    for t in range(1, n, 2):
        rk = rank_mod(config_rows(S1, S2, S3, m, n, g, p, t), p)
        best = max(best, rk)
        if best == 2 * m + 2:
            break
    return best


def char0_valid(S1, S2, S3, m, n):
    return char0_rank(S1, S2, S3, m, n) < 2 * m + 2


# ----------------------------------------------------------------------------------------
# polynomials over F_p (coefficient lists, low degree first)
# ----------------------------------------------------------------------------------------

def ptrim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, b, p):
    a = ptrim([x % p for x in a])
    b = ptrim([x % p for x in b])
    if not b:
        raise ZeroDivisionError
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        f = a[-1] * inv % p
        sh = len(a) - len(b)
        for i in range(len(b)):
            a[sh + i] = (a[sh + i] - f * b[i]) % p
        ptrim(a)
    return a


def pdivexact(a, b, p):
    a = ptrim([x % p for x in a])
    b = ptrim([x % p for x in b])
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        f = a[-1] * inv % p
        sh = len(a) - len(b)
        q[sh] = f
        for i in range(len(b)):
            a[sh + i] = (a[sh + i] - f * b[i]) % p
        ptrim(a)
    assert not a, "division not exact"
    return q


def pgcd(a, b, p):
    a = ptrim([x % p for x in a])
    b = ptrim([x % p for x in b])
    while b:
        a, b = b, pmod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [x * inv % p for x in a]
    return a


def peval(a, x, p):
    v = 0
    for c in reversed(a):
        v = (v * x + c) % p
    return v


def grid_roots(a, n, g, p):
    """exponents i with a(g^i) = 0"""
    out = []
    x = 1
    for i in range(n):
        if peval(a, x, p) == 0:
            out.append(i)
        x = x * g % p
    return out


def reduce_pair(Pc, Qc, n, g, p):
    """gcd-reduce (P,Q); return (m', S1, S2, S3) of the reduced map"""
    G = pgcd(Pc, Qc, p)
    P = pdivexact(Pc, G, p) if len(G) > 1 else ptrim([x % p for x in Pc])
    Q = pdivexact(Qc, G, p) if len(G) > 1 else ptrim([x % p for x in Qc])
    m = max(len(P), len(Q)) - 1
    R = ptrim([(a - b) % p for a, b in zip(P + [0] * (len(Q) - len(P)), Q + [0] * (len(P) - len(Q)))])
    return m, grid_roots(P, n, g, p), grid_roots(Q, n, g, p), grid_roots(R, n, g, p)


# ----------------------------------------------------------------------------------------
# symmetry: affine group i -> t*i + b (t odd), and fibre permutations
# ----------------------------------------------------------------------------------------

def canon_set(S, n):
    """lexicographically least image (as sorted tuple) of S under i -> t i + b"""
    best = None
    for t in range(1, n, 2):
        T = [(t * i) % n for i in S]
        for b in range(n):
            img = tuple(sorted((x + b) % n for x in T))
            if best is None or img < best:
                best = img
    return best


def canon_config(S1, S2, S3, n):
    """canonical form of an unordered triple of fibres under the affine group"""
    best = None
    fibres = [tuple(S1), tuple(S2), tuple(S3)]
    for t in range(1, n, 2):
        for b in range(n):
            imgs = [tuple(sorted((t * i + b) % n for i in F)) for F in fibres]
            key = tuple(sorted(imgs, key=lambda s: (-len(s), s)))
            if best is None or key < best:
                best = key
    return best


def F_full(n, M):
    """largest full-fibre degree d <= M (odd part 1 or 3, 3d <= n)"""
    best = 0
    d = 1
    while d <= M:
        for c in (d, 3 * d):
            if c <= M and 3 * c <= n:
                best = max(best, c)
        d *= 2
    return best
