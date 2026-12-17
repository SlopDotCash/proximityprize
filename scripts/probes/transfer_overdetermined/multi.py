#!/usr/bin/env python3
"""Primes predicted by the obstruction group, tested directly.

For every accidental class T in the census files raw_<n>_<d>_<p>.txt with finite Q(T), every
prime q = 1 mod n with (q - 1) | exp(Q(T)) is a candidate (when the cyclotomic units generate
F_q^*, a pencil at q needs a surjection Q(T) -> Z/(q-1)).  Each candidate is tested directly in F_q
at all n/2 primitive n-th roots of unity.  Reports triples that are pencils at two or more primes.
Usage: multi.py RAWDIR n d
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from pog import Dyadic, obstruction_group, is_prime  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from acc_rank import load_raw  # noqa: E402


def fp_test(n, p, g, A, B, C):
    def Z(S, X):
        r = 1
        for s in S:
            r = r * (X - pow(g, s, p)) % p
        return r
    vals = set()
    for c in C:
        X = pow(g, c, p)
        vals.add(Z(B, X) * pow(Z(A, X), p - 2, p) % p)
        if len(vals) > 1:
            return False
    return True


def pencil_gs(n, q, T):
    for a in range(2, q):
        z = pow(a, (q - 1) // n, q)
        if pow(z, n // 2, q) != 1:
            break
    return [pow(z, u, q) for u in range(1, n, 2) if fp_test(n, q, pow(z, u, q), *T)]


def divisors(m):
    ds = []
    i = 1
    while i * i <= m:
        if m % i == 0:
            ds += [i, m // i]
        i += 1
    return sorted(set(ds))


def main():
    if len(sys.argv) != 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    rawdir, n, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    dy = Dyadic(n)
    files = glob.glob(os.path.join(rawdir, "raw_%d_%d_*.txt" % (n, d)))
    ps = sorted(int(f.rsplit("_", 1)[1][:-4]) for f in files)
    seen = set()
    nfin = nmulti = 0
    for p in ps:
        try:
            cl = load_raw(os.path.join(rawdir, "raw_%d_%d_%d.txt" % (n, d, p)), n)
        except AssertionError:
            continue
        for T in cl:
            if T in seen or char0_pencil(*T, n):
                continue
            seen.add(T)
            inv, free = obstruction_group(dy, *[list(S) for S in T])
            if free:
                continue
            nfin += 1
            e = max(inv)
            qs = [q + 1 for q in divisors(e) if (q + 1) % n == 1 and is_prime(q + 1)]
            hit = [(q, len(pencil_gs(n, q, T))) for q in qs]
            hit = [h for h in hit if h[1]]
            if len(hit) > 1:
                nmulti += 1
                print("MULTI T=%s Q=%s primes(ng)=%s" % (T, inv, hit), flush=True)
    print("finite-Q accidental classes: %d; pencils at >= 2 primes: %d" % (nfin, nmulti))


if __name__ == "__main__":
    main()
