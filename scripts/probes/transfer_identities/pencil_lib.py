"""Shared helpers: exact arithmetic in Z[zeta_N] (N a power of two) and F_p, pencil tests.

Exponent masks: bit i <-> root zeta^i (char 0) or g^i (F_p, g the generator chosen by enum_pencils).
"""
import subprocess, os

HERE = os.path.dirname(os.path.abspath(__file__))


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


def read_fibre_census(path, N, d, p, *, sol=False):
    """Read all disjoint triples before starting any field arithmetic.

    The cyclotomic basis and gen_mu both assume N is a power of two.
    Prime testing here is restricted to the 64-bit range of the census.
    """
    if N < 2 or N & (N - 1) or d < 1 or 3 * d > N:
        raise ValueError("need power-of-two N and 1 <= 3d <= N")
    if p >= 2**64 or (p - 1) % N or not is_prime(p):
        raise ValueError("need a prime p < 2^64 congruent to 1 mod N")
    parsed = []
    with open(path, encoding="utf-8") as source:
        for number, line in enumerate(source, 1):
            tokens = line.split()
            if not tokens or tokens[0].startswith("#"):
                continue
            if sol:
                if not tokens[0].startswith("SOL"):
                    continue
                if tokens.pop(0) != "SOL":
                    raise ValueError(f"{path}:{number}: malformed SOL tag")
            try:
                if any(not x or any(ch not in "0123456789abcdefABCDEF" for ch in x) for x in tokens):
                    raise ValueError
                a, b, c = masks = tuple(int(x, 16) for x in tokens)
            except ValueError as error:
                raise ValueError(f"{path}:{number}: need three hex masks") from error
            if any(m < 0 or m.bit_length() > N or m.bit_count() != d for m in masks):
                raise ValueError(f"{path}:{number}: masks must set exactly {d} bits below {N}")
            if a & b or a & c or b & c:
                raise ValueError(f"{path}:{number}: fibre masks must be disjoint")
            parsed.append(masks)
    if not parsed:
        raise ValueError(f"{path}: no {'SOL' if sol else 'census'} lines")
    return parsed


def primes_1_mod(N, lo, hi):
    out = []
    p = ((lo - 1) // N) * N + 1
    if p < lo:
        p += N
    while p <= hi:
        if is_prime(p):
            out.append(p)
        p += N
    return out


def mask_to_set(m, N):
    return [i for i in range(N) if m >> i & 1]


# ---------- Z[zeta_N] arithmetic: elements are tuples of length N/2 (mod x^{N/2}+1) ----------
class Cyc:
    def __init__(self, N):
        self.N = N
        self.h = N // 2

    def zero(self):
        return [0] * self.h

    def one(self):
        v = [0] * self.h
        v[0] = 1
        return v

    def root(self, e):
        e %= self.N
        v = [0] * self.h
        if e < self.h:
            v[e] = 1
        else:
            v[e - self.h] = -1
        return v

    def add(self, a, b):
        return [x + y for x, y in zip(a, b)]

    def sub(self, a, b):
        return [x - y for x, y in zip(a, b)]

    def neg(self, a):
        return [-x for x in a]

    def mul(self, a, b):
        h = self.h
        r = [0] * h
        for i, x in enumerate(a):
            if x == 0:
                continue
            for j, y in enumerate(b):
                if y == 0:
                    continue
                k = i + j
                if k < h:
                    r[k] += x * y
                else:
                    r[k - h] -= x * y
        return r

    def is_zero(self, a):
        return all(x == 0 for x in a)

    def locator(self, S):
        """monic prod_{s in S} (X - zeta^s), coefficient list low->high, entries in Z[zeta]."""
        poly = [self.one()]
        for s in S:
            z = self.root(s)
            new = [self.zero() for _ in range(len(poly) + 1)]
            for k, c in enumerate(poly):
                new[k + 1] = self.add(new[k + 1], c)
                new[k] = self.sub(new[k], self.mul(z, c))
            poly = new
        return poly


def char0_pencil(N, A, B, C):
    """True iff Z_A, Z_B, Z_C (complex N-th roots, exponent sets) are linearly dependent."""
    K = Cyc(N)
    ZA, ZB, ZC = K.locator(A), K.locator(B), K.locator(C)
    d = len(A)
    U = [K.sub(ZB[k], ZA[k]) for k in range(d)]
    V = [K.sub(ZC[k], ZA[k]) for k in range(d)]
    t = max(k for k in range(d) if not K.is_zero(U[k]))
    for k in range(d):
        if not K.is_zero(K.sub(K.mul(V[t], U[k]), K.mul(U[t], V[k]))):
            return False
    return True


# ---------- F_p helpers ----------
def gen_mu(N, p):
    """Same generator choice as enum_pencils.cpp."""
    for a in range(2, p):
        x = pow(a, (p - 1) // N, p)
        if pow(x, N // 2, p) != 1:
            return x
    raise ValueError


def polymul_lin(poly, x, p):
    new = [0] * (len(poly) + 1)
    for k, c in enumerate(poly):
        new[k + 1] = (new[k + 1] + c) % p
        new[k] = (new[k] - x * c) % p
    return new


def locator_p(pts, p):
    poly = [1]
    for x in pts:
        poly = polymul_lin(poly, x, p)
    return poly


def run_enum(N, d, p, threads=8, timeout=None):
    exe = os.path.join(HERE, "enum_pencils")
    out = subprocess.run([exe, str(N), str(d), str(p), str(threads)], capture_output=True, text=True,
                         timeout=timeout, check=True).stdout
    lines = out.strip().split("\n")
    header = lines[0]
    g = int(header.split("g=")[1].split()[0])
    triples = []
    for ln in lines[1:]:
        if ln.strip():
            triples.append(tuple(int(x, 16) for x in ln.split()))
    return g, triples


def antipodal(m, N):
    h = N // 2
    S = mask_to_set(m, N)
    return all(((s + h) % N) in S for s in S)


def same_parity(m, N):
    S = mask_to_set(m, N)
    return len(set(s % 2 for s in S)) <= 1
