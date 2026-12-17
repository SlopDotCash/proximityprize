#!/usr/bin/env python3
"""S16 lane 11 probe: what a low (first) moment gives for a sup bound, on the dual side.

For mu_n in F_p^x, d = (p-1)/n, and a prefix [1,t], the prefix count of the coset g^k mu_n is

    c_t[k] = #( g^k mu_n  intersect  [1,t] ),      k = 0..d-1,

and its discrete Fourier transform over Z/d is the family of character sums

    S_j(t) = sum_{m <= t} chi_j(m),    chi_j(m) = exp(2 pi i j ind(m) / d),

over the d characters of F_p^x that are trivial on mu_n.  Hence exactly

    c_t[k] - n t/(p-1) = (1/d) sum_{j != 0} conj(chi_j(g^k)) S_j(t)

and the sup over cosets of the prefix deviation is at most the FIRST ABSOLUTE MOMENT

    L1(t) = (1/d) sum_{j != 0} |S_j(t)|

of the character sums over this thin family.  This is the one place where a low moment
(the object of Harper's method: E|S| is of order sqrt(t)/(log log t)^{1/4}) bounds a
maximum.  The probe measures what it buys:

    sup    = max_k |c_t[k] - n t/(p-1)|               (the object of the certificate)
    rand   = sqrt(n t/p)                               (its random scale)
    L1, L2 = first moment and root mean square of |S_j(t)|, j != 0
    floor  = L2^3 / L4^2                               (Hoelder lower bound for L1)

All counts are exact integers; the transform is a double-precision FFT, checked by the
Parseval identity sum_k (c[k]-mean)^2 = (1/d) sum_{j != 0} |S_j|^2 to 1e-9 relative.

Usage: python s16_l11_dual_l1.py
"""
import math
import os

import numpy as np


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def primitive_root(p):
    fac, m, q = [], p - 1, 2
    while q * q <= m:
        if m % q == 0:
            fac.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        fac.append(m)
    g = 2
    while not all(pow(g, (p - 1) // f, p) != 1 for f in fac):
        g += 1
    return g


def index_mod_d(p, g, d):
    """ind[m] = (discrete log of m) mod d, for m = 1..p-1 (ind[0] unused)."""
    ind = np.zeros(p, dtype=np.int64)
    # powers of g in blocks, exact in int64 for p < 2^31
    x = 1
    block = 1 << 16
    pw = np.empty(p - 1, dtype=np.int64)
    # sequential doubling: pw[0:L] known -> pw[L:2L] = pw[0:L] * g^L mod p
    pw[0] = 1
    L = 1
    while L < p - 1:
        gl = pow(g, L, p)
        m = min(L, p - 1 - L)
        pw[L:L + m] = pw[:m] * gl % p
        L += m
    ind[pw] = np.arange(p - 1, dtype=np.int64) % d
    return ind


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    out = open(os.path.join(here, "_out_s16_l11_dual_l1.txt"), "w")

    def emit(s):
        print(s)
        out.write(s + "\n")

    emit("n p d t | sup rand sup/rand | L1 L1/sqrt(t) L1/L2 floor/sqrt(t) | L1/sup sqrt(d)")
    for n, lp in ((64, 18), (64, 22), (64, 26), (256, 20), (256, 24), (256, 28), (1024, 24),
                  (1024, 28)):
        p = (1 << lp) - ((1 << lp) % n) + 1
        while not is_prime(p):
            p += n
        g = primitive_root(p)
        d = (p - 1) // n
        ind = index_mod_d(p, g, d)
        for te in range(6, lp, 2):
            t = 1 << te
            c = np.bincount(ind[1:t + 1], minlength=d).astype(np.float64)
            mean = n * t / (p - 1)
            dev = c - mean
            S = np.fft.fft(c)
            a = np.abs(S[1:])
            par_l = float((dev * dev).sum())
            par_r = float((a * a).sum()) / d
            assert abs(par_l - par_r) <= 1e-9 * max(1.0, par_l), (par_l, par_r)
            sup = float(np.abs(dev).max())
            rand = math.sqrt(n * t / p)
            L1 = float(a.sum()) / d
            L2 = math.sqrt(float((a * a).sum()) / d)
            L4 = (float((a ** 4).sum()) / d) ** 0.25
            floor = L2 ** 3 / L4 ** 2
            emit("%d %d %d 2^%d | %.3f %.3f %.2f | %.3f %.4f %.4f %.4f | %.1f %.1f" % (
                n, p, d, te, sup, rand, sup / rand, L1, L1 / math.sqrt(t), L1 / L2,
                floor / math.sqrt(t), L1 / sup, math.sqrt(d)))
    out.close()


if __name__ == "__main__":
    main()
