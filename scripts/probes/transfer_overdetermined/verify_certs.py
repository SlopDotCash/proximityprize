#!/usr/bin/env python3
"""Standalone check (standard library only) of the large-prime accidental split pencils of
docs/research/proximity-gap/split-pencil-accident-census.md.

Each certificate is (n, p, A, B, C): disjoint d-subsets of Z/n, point i <-> g^i.  For every
primitive n-th root of unity g in F_p the script tests whether Z_C = alpha Z_A + beta Z_B, i.e.
whether the three locators are linearly dependent (rank of the 3 x (d+1) coefficient matrix is 2),
and it tests over Z[zeta_n] = Z[x]/(x^{n/2}+1) that the triple is NOT a characteristic-0 pencil
(the difference vectors Z_B - Z_A and Z_C - Z_A are not proportional).
Usage: verify_certs.py [--help]
"""
import sys

CERTS = [
    (32, 9697, (0, 2, 6, 16, 26, 30), (1, 3, 7, 15, 22, 28), (4, 10, 17, 25, 29, 31)),
    (32, 9697, (0, 2, 6, 16, 26, 30), (1, 4, 9, 10, 13, 15), (17, 19, 22, 23, 28, 31)),
    (32, 9697, (0, 2, 6, 16, 26, 30), (1, 5, 10, 20, 23, 25), (7, 9, 12, 22, 27, 31)),
    (32, 9697, (0, 2, 6, 16, 26, 30), (7, 9, 10, 17, 20, 21), (11, 12, 15, 22, 23, 25)),
    (32, 7681, (0, 1, 7, 16, 25, 31), (2, 4, 8, 9, 11, 12), (20, 21, 23, 24, 28, 30)),
    (32, 5953, (0, 1, 3, 16, 17, 30), (2, 6, 12, 21, 27, 31), (11, 13, 14, 19, 20, 22)),
    (32, 9697, (0, 1, 3, 29, 31), (5, 12, 13, 15, 22), (10, 17, 19, 20, 27)),
]


def locator_mod_p(pts, p):
    c = [1]
    for r in pts:
        nc = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            nc[i] = (nc[i] - r * a) % p
            nc[i + 1] = (nc[i + 1] + a) % p
        c = nc
    return c


def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rk, col, m = 0, 0, len(rows[0])
    while rk < len(rows) and col < m:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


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


def locator_char0(S, n):
    """Coefficients (each an element of Z[zeta_n] as a list of length n/2) of prod (X - zeta^s)."""
    h = n // 2

    def root(e):
        v = [0] * h
        e %= n
        if e < h:
            v[e] = 1
        else:
            v[e - h] = -1
        return v
    coeffs = [root(0)]
    for s in S:
        z = root(s)
        new = [[0] * h for _ in range(len(coeffs) + 1)]
        for i, c in enumerate(coeffs):
            new[i + 1] = [a + b for a, b in zip(new[i + 1], c)]
            zc = cyc_mul(z, c, h)
            new[i] = [a - b for a, b in zip(new[i], zc)]
        coeffs = new
    return coeffs


def char0_pencil(A, B, C, n):
    h = n // 2
    ZA, ZB, ZC = (locator_char0(S, n) for S in (A, B, C))
    U = [[x - y for x, y in zip(b, a)] for a, b in zip(ZA, ZB)]
    V = [[x - y for x, y in zip(c, a)] for a, c in zip(ZA, ZC)]
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            if cyc_mul(U[i], V[j], h) != cyc_mul(U[j], V[i], h):
                return False
    return True


def is_prime(q):
    return q > 1 and all(q % i for i in range(2, int(q ** 0.5) + 1))


def main():
    if len(sys.argv) > 1:
        sys.exit(__doc__)
    for n, p, A, B, C in CERTS:
        assert is_prime(p) and (p - 1) % n == 0
        assert len(set(A) | set(B) | set(C)) == 3 * len(A)
        z = next(pow(a, (p - 1) // n, p) for a in range(2, p) if pow(pow(a, (p - 1) // n, p), n // 2, p) != 1)
        gs = []
        for u in range(1, n, 2):
            g = pow(z, u, p)
            rows = [locator_mod_p([pow(g, s, p) for s in S], p) for S in (A, B, C)]
            if rank_mod_p(rows, p) == 2:
                gs.append(g)
        c0 = char0_pencil(A, B, C, n)
        print("(n,d,p)=(%d,%d,%d) A=%s B=%s C=%s: F_p pencil at g in %s; characteristic-0 pencil: %s"
              % (n, len(A), p, A, B, C, gs, c0))
        assert gs and not c0
    print("all %d certificates verified" % len(CERTS))


if __name__ == "__main__":
    main()
