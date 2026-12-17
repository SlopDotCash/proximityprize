"""Self-contained check of the explicit counterexample certificates in transfer-identities.md.

For each certificate (n, p, g, A, B, C) with exponent sets A, B, C (point i <-> g^i in F_p):
  1. g has multiplicative order exactly n modulo p, p prime, n | p - 1;
  2. A, B, C are pairwise disjoint of the same size d;
  3. the monic locators Z_A, Z_B, Z_C in F_p[X] are linearly dependent (three full fibres of
     the degree-d map Z_A/Z_B), with the explicit alpha, beta in Z_C = alpha Z_A + beta Z_B;
  4. over the complex n-th roots of unity (exact arithmetic in Z[x]/(x^{n/2}+1)) the same exponent
     sets are NOT dependent;
  5. no fibre is antipodal (closed under i -> i + n/2) and the three fibres do not lie in one
     coset of mu_{n/2} (in all but one certificate no fibre lies in a single parity class).
No imports beyond the standard library.  Run: python3 certificates.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: certificates.py")


CERTS = [
    # (n, p, g, A, B, C, note)
    (64, 193, 125,
     [6, 14, 18, 20, 27, 36, 38, 41, 45, 49, 62],
     [2, 15, 19, 23, 26, 28, 37, 44, 46, 50, 58],
     [0, 4, 10, 11, 13, 30, 34, 51, 53, 54, 60], "d=11 > n/6, d >= 11, p = 3n+1"),
    (64, 257, 81,
     [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52],
     [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63],
     [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62], "d=11, p = 4n+1"),
    (64, 449, 391,
     [5, 16, 19, 20, 21, 26, 27, 49, 53, 55, 62],
     [2, 9, 11, 15, 37, 38, 43, 44, 45, 48, 59],
     [1, 8, 12, 25, 29, 32, 35, 39, 52, 56, 63], "d=11, p = 7n+1"),
    (64, 193, 125,
     [1, 6, 11, 18, 19, 20, 21, 27, 28, 35, 50, 55, 60, 62],
     [2, 4, 9, 14, 29, 36, 37, 43, 44, 45, 46, 53, 58, 63],
     [0, 3, 8, 13, 16, 23, 24, 32, 40, 41, 48, 51, 56, 61], "d=14 = n/4-2 (odd part 7), p = 3n+1"),
    (32, 193, 185,
     [0, 3, 7, 10, 11, 12, 16], [14, 18, 19, 20, 23, 27, 30], [1, 2, 9, 21, 28, 29, 31],
     "d=7 = n/4-1, p = 6n+1"),
    (32, 257, 136,
     [0, 4, 6, 8, 10, 12, 16], [2, 5, 7, 15, 17, 19, 26], [1, 9, 11, 14, 22, 29, 31],
     "d=7 = n/4-1, p = 8n+1 (A lies in the even class, B and C do not)"),
    (32, 353, 294,
     [0, 2, 4, 12, 15, 21, 24], [1, 6, 9, 13, 20, 26, 28], [3, 8, 10, 16, 23, 27, 30],
     "d=7 = n/4-1, p = 11n+1"),
    (32, 97, 28,
     [6, 8, 10, 13, 15, 27], [5, 17, 19, 22, 24, 26], [0, 1, 4, 16, 28, 31],
     "d=6 = n/4-2, p = 3n+1 (char-0 pencils of degree 6 on mu_32 are all antipodal)"),
]


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def locator_p(pts, p):
    poly = [1]
    for x in pts:
        new = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            new[k + 1] = (new[k + 1] + c) % p
            new[k] = (new[k] - x * c) % p
        poly = new
    return poly


def cyc_mul(a, b, h):
    r = [0] * h
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j
                    if k < h:
                        r[k] += x * y
                    else:
                        r[k - h] -= x * y
    return r


def cyc_root(e, n):
    h = n // 2
    e %= n
    v = [0] * h
    if e < h:
        v[e] = 1
    else:
        v[e - h] = -1
    return v


def locator_char0(S, n):
    h = n // 2
    one = [1] + [0] * (h - 1)
    poly = [one]
    for s in S:
        z = cyc_root(s, n)
        new = [[0] * h for _ in range(len(poly) + 1)]
        for k, c in enumerate(poly):
            new[k + 1] = [x + y for x, y in zip(new[k + 1], c)]
            zc = cyc_mul(z, c, h)
            new[k] = [x - y for x, y in zip(new[k], zc)]
        poly = new
    return poly


def char0_dependent(A, B, C, n):
    h = n // 2
    ZA, ZB, ZC = (locator_char0(S, n) for S in (A, B, C))
    d = len(A)
    U = [[x - y for x, y in zip(ZB[k], ZA[k])] for k in range(d)]
    V = [[x - y for x, y in zip(ZC[k], ZA[k])] for k in range(d)]
    t = max(k for k in range(d) if any(U[k]))
    for k in range(d):
        lhs = cyc_mul(V[t], U[k], h)
        rhs = cyc_mul(U[t], V[k], h)
        if lhs != rhs:
            return False
    return True


def main():
    for (n, p, g, A, B, C, note) in CERTS:
        d = len(A)
        assert is_prime(p) and (p - 1) % n == 0
        assert pow(g, n, p) == 1 and pow(g, n // 2, p) != 1
        assert len(B) == d and len(C) == d
        assert not (set(A) & set(B)) and not (set(A) & set(C)) and not (set(B) & set(C))
        pts = [pow(g, i, p) for i in range(n)]
        ZA, ZB, ZC = (locator_p([pts[i] for i in S], p) for S in (A, B, C))
        U = [(ZB[k] - ZA[k]) % p for k in range(d + 1)]
        V = [(ZC[k] - ZA[k]) % p for k in range(d + 1)]
        t = max(k for k in range(d) if U[k])
        beta = V[t] * pow(U[t], p - 2, p) % p
        alpha = (1 - beta) % p
        dep = all((ZC[k] - alpha * ZA[k] - beta * ZB[k]) % p == 0 for k in range(d + 1))
        c0 = char0_dependent(A, B, C, n)
        anti = [all((s + n // 2) % n in S for s in S) for S in (A, B, C)]
        par = [len({s % 2 for s in S}) == 1 for S in (A, B, C)]
        print("n=%d d=%d p=%d g=%d: F_p-pencil %s (alpha=%d, beta=%d); char-0 pencil %s; antipodal %s; one parity %s  [%s]"
              % (n, d, p, g, dep, alpha, beta, c0, anti, par, note))
        same_coset = all(par) and len({S[0] % 2 for S in (A, B, C)}) == 1
        assert dep and not c0 and not any(anti) and not same_coset
    print("all certificates verified")


if __name__ == "__main__":
    main()
