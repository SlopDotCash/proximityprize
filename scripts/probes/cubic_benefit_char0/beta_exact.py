"""Exact reconstruction of the extra root beta of a defect-1 fibre (V linear over K = Q(zeta_n))
from its images under all n/2 Galois conjugates modulo a large prime p (fixed embedding), then
rational reconstruction of the power-basis coordinates.  Verifies the reconstruction modulo a
second prime."""
import sys, json
from fractions import Fraction
from cb_lib import *

def ratrec(a, p):
    # rational reconstruction: find r/s = a mod p with |r|, s < sqrt(p/2)
    from math import isqrt
    bound = isqrt(p // 2)
    r0, r1 = p, a % p
    s0, s1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    return Fraction(r1, s1) if s1 > 0 else Fraction(-r1, -s1)

def extra_root_images(S1, S2, S3, m, n, p, g):
    imgs = {}
    for t in range(1, n, 2):
        T1 = [(t * i) % n for i in S1]; T2 = [(t * i) % n for i in S2]; T3 = [(t * i) % n for i in S3]
        rows = config_rows(T1, T2, T3, m, n, g, p)
        ker = kernel_mod(rows, 2 * m + 2, p)
        assert len(ker) == 1, len(ker)
        v = ker[0]
        Pc, Qc = v[:m + 1], v[m + 1:]
        pts = [pow(g, i, p) for i in range(n)]
        # divide Q by Z_T2
        Z = [1]
        for s in T2:
            x = pts[s]; nz = [0] * (len(Z) + 1)
            for i, a in enumerate(Z):
                nz[i + 1] = (nz[i + 1] + a) % p; nz[i] = (nz[i] - a * x) % p
            Z = nz
        V = pdivexact(Qc, Z, p)
        V = ptrim(V)
        assert len(V) == 2, V
        imgs[t] = (-V[0] * pow(V[1], p - 2, p)) % p
    return imgs

def reconstruct(imgs, n, p, g):
    h = n // 2
    ts = sorted(imgs)
    # solve sum_k b_k g^{t k} = imgs[t]
    rows = [[pow(g, (t * k) % n, p) for k in range(h)] + [imgs[t]] for t in ts]
    # gaussian elimination
    M = rows
    for c in range(h):
        piv = next(i for i in range(c, h) if M[i][c] % p)
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], p - 2, p)
        M[c] = [x * inv % p for x in M[c]]
        for i in range(h):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[c])]
    return [M[k][h] for k in range(h)]

if __name__ == "__main__":
    n, m = 32, 5
    # Refuse a missing, extra, malformed or misshapen CONFIGS_JSON
    # instead of tracebacking (no argument iterated None after the
    # prime search; a bogus argument died in json.loads) or silently
    # dropping extra arguments.  Shape rules mirror symm.py.
    if len(sys.argv) != 2:
        sys.exit("usage: beta_exact.py CONFIGS_JSON")
    if not __debug__:
        sys.exit("Run with assertions enabled")
    try:
        cfgs = json.loads(sys.argv[1])
    except (ValueError, RecursionError) as e:
        sys.exit(f"invalid argument: {e}")
    if not isinstance(cfgs, list) or not cfgs:
        sys.exit("configs must be a non-empty JSON list")
    for c in cfgs:
        if not isinstance(c, list) or len(c) != 3:
            sys.exit("each configuration must have exactly three fibres")
        for fibre in c:
            if (not isinstance(fibre, list)
                    or any(not isinstance(i, int) or isinstance(i, bool)
                           or not 0 <= i < n for i in fibre)
                    or len(set(fibre)) != len(fibre)):
                sys.exit(f"fibre must be distinct exponents in [0, {n}): {fibre!r}")
        if len(set(map(frozenset, c))) != 3:
            sys.exit("the three fibres must be distinct")
    p = prime_1_mod(n, 2 ** 120); g = primitive_nth_root(n, p)
    p2 = prime_1_mod(n, 2 ** 100); g2 = primitive_nth_root(n, p2)
    for (S1, S2, S3) in cfgs:
        imgs = extra_root_images(S1, S2, S3, m, n, p, g)
        coef = reconstruct(imgs, n, p, g)
        rat = [ratrec(c, p) for c in coef]
        # check with second prime: images of the reconstructed beta must be roots of V there
        imgs2 = extra_root_images(S1, S2, S3, m, n, p2, g2)
        ok = True
        for t, val in imgs2.items():
            s = 0
            for k, q in enumerate(rat):
                s = (s + (q.numerator % p2) * pow(q.denominator, p2 - 2, p2) * pow(g2, (t * k) % n, p2)) % p2
            ok &= (s == val)
        dens = sorted(set(q.denominator for q in rat))
        print("config", S1, S2, S3)
        print("  beta = sum_k b_k zeta^k, b =", [str(q) for q in rat])
        print("  denominators", dens, " verified at second prime:", ok)
