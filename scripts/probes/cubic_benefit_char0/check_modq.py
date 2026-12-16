"""Exact check of the reduction lemma for defect-1 extra roots (report section 9.2) on the one-full
(5,4,4) classes of mu_32 (degree 5): A1 full, A2 + extra root b, A3 + extra root g.

Normalisation: P = Z_A1, Q = Z_A2 (X - b), R = Z_A3 (X - g) monic of degree m, P - lam Q = mu R.
Lemma (PROVED in the report):
  (i)   lam + mu = 1;
  (ii)  (lam) = d_b * (power of the prime above 2), (mu) = d_g * (power of the prime above 2),
        where d_b, d_g are the denominator ideals of b, g; in particular the odd parts of
        N(lam), N(mu) equal N(d_b), N(d_g);
  (iii) d_b and d_g are coprime;
  (iv)  modulo every prime q | d_b the configuration becomes (A1, A2 u {inf}, A3 u {g mod q}):
        there are P, Q over F_q with deg P <= m, deg Q <= m - 1, P = 0 on A1, Q = 0 on A2,
        P = Q on A3.  (Symmetrically for q | d_g with deg(P - Q) <= m - 1.)
Everything is computed exactly: b, g, lam are reconstructed in Q(zeta_32) from all Galois
conjugates modulo a 120-bit prime and verified modulo a second prime; norms are exact
determinants over Q; (iv) is an exact rank computation over F_q for each of the 16 primes above q.
usage: python3 check_modq.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_modq.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

import json, os
from fractions import Fraction
from cb_lib import prime_1_mod, primitive_nth_root, config_rows, kernel_mod, pdivexact, ptrim, rank_mod
from beta_exact import ratrec, reconstruct


def mulmat(alpha, h):
    """matrix of multiplication by alpha on Q[z]/(z^h + 1)"""
    M = [[Fraction(0)] * h for _ in range(h)]
    for j in range(h):
        for i, a in enumerate(alpha):
            k = i + j
            if k < h: M[k][j] += a
            else: M[k - h][j] -= a
    return M


def det(M):
    M = [row[:] for row in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def oddpart(q):
    q = abs(q); num, den = q.numerator, q.denominator
    while num % 2 == 0: num //= 2
    while den % 2 == 0: den //= 2
    return Fraction(num, den)

N_, M_ = 32, 5
H = N_ // 2


def images(S1, S2, S3, m, n, p, g):
    """for every odd t: (b, g_root, lam) of the conjugate configuration, as elements of F_p"""
    out = {}
    pts = [pow(g, i, p) for i in range(n)]
    for t in range(1, n, 2):
        T = [[(t * i) % n for i in S] for S in (S1, S2, S3)]
        ker = kernel_mod(config_rows(T[0], T[1], T[2], m, n, g, p), 2 * m + 2, p)
        assert len(ker) == 1
        v = ker[0]
        Pc, Qc = v[:m + 1], v[m + 1:]
        def loc(S):
            Z = [1]
            for s in S:
                x = pts[s]; nz = [0] * (len(Z) + 1)
                for i, a in enumerate(Z):
                    nz[i + 1] = (nz[i + 1] + a) % p; nz[i] = (nz[i] - a * x) % p
                Z = nz
            return Z
        V = ptrim(pdivexact(Qc, loc(T[1]), p)); assert len(V) == 2
        Rc = [(a - b) % p for a, b in zip(Pc, Qc)]
        W = ptrim(pdivexact(Rc, loc(T[2]), p)); assert len(W) == 2
        broot = (-V[0] * pow(V[1], p - 2, p)) % p
        groot = (-W[0] * pow(W[1], p - 2, p)) % p
        lam = Qc[m] * pow(Pc[m], p - 2, p) % p          # Q/lc(P) has leading coefficient lam
        mu = Rc[m] * pow(Pc[m], p - 2, p) % p
        out[t] = (broot, groot, lam, mu)
    return out


def exact_elements(S1, S2, S3):
    p = prime_1_mod(N_, 2 ** 120); gp = primitive_nth_root(N_, p)
    p2 = prime_1_mod(N_, 2 ** 100); gp2 = primitive_nth_root(N_, p2)
    im = images(S1, S2, S3, M_, N_, p, gp)
    im2 = images(S1, S2, S3, M_, N_, p2, gp2)
    els = []
    for k in range(4):
        coef = [ratrec(c, p) for c in reconstruct({t: im[t][k] for t in im}, N_, p, gp)]
        assert all(c is not None for c in coef)
        # verify modulo the second prime
        for t, val in im2.items():
            s = 0
            for j, q in enumerate(coef):
                s = (s + (q.numerator % p2) * pow(q.denominator, p2 - 2, p2) * pow(gp2, (t * j) % N_, p2)) % p2
            assert s == val[k], "second-prime verification failed"
        els.append(coef)
    return els  # b, g, lam, mu as coefficient lists in the basis 1, z, ..., z^15 (z^16 = -1)


def norm(alpha):
    return det(mulmat(alpha, H))


def den_lcm(alpha):
    from math import lcm
    d = 1
    for c in alpha:
        d = lcm(d, c.denominator)
    return d


def realizable_mod_q(S1, S2, S3, m, q, w, degQ, degR=None):
    """F_q system with zeta -> w: deg P <= m, deg Q <= degQ, P = 0 on S1, Q = 0 on S2, P = Q on S3,
    and (optionally) deg(P - Q) <= degR.  Returns kernel dimension."""
    rows = []
    def pw(i, d):
        x = pow(w, i, q); out = [1]
        for _ in range(d):
            out.append(out[-1] * x % q)
        return out
    ncol = (m + 1) + (degQ + 1)
    for i in S1:
        rows.append(pw(i, m) + [0] * (degQ + 1))
    for i in S2:
        rows.append([0] * (m + 1) + pw(i, degQ))
    for i in S3:
        a = pw(i, m); b = pw(i, degQ)
        rows.append(a + [(-v) % q for v in b])
    if degR is not None:
        # coefficients of X^j, j > degR, of P - Q vanish
        for j in range(degR + 1, m + 1):
            row = [0] * ncol
            row[j] = 1
            if j <= degQ:
                row[m + 1 + j] = q - 1
            rows.append(row)
    return ncol - rank_mod(rows, q)


def roots_mod(q, n):
    g = primitive_nth_root(n, q)
    return [pow(g, t, q) for t in range(1, n, 2)]


def main():
    cfgs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sel544.json')))
    for S1, S2, S3 in cfgs:
        b, g, lam, mu = exact_elements(S1, S2, S3)
        one = [Fraction(1)] + [Fraction(0)] * (H - 1)
        sum_ok = all(x + y == z for x, y, z in zip(lam, mu, one))
        Nl, Nm, Nb, Ng = norm(lam), norm(mu), norm(b), norm(g)
        db, dg = den_lcm(b), den_lcm(g)
        print(f"config {S1} {S2} {S3}")
        print(f"  lam + mu = 1 exactly: {sum_ok}")
        print(f"  N(b) = {Nb}, N(g) = {Ng}; coordinate denominators of b, g: {db}, {dg}")
        print(f"  odd part of N(lam) = {oddpart(Nl)}, odd part of N(mu) = {oddpart(Nm)}")
        for q, el, name, degQ, degR in ((db, b, "b", M_ - 1, None), (dg, g, "g", M_, M_ - 1)):
            if q == 1:
                continue
            if (q - 1) % N_ != 0:
                print(f"  primes above {q}: residue degree > 1 (q = {q % N_} mod {N_}); F_q check skipped")
                continue
            res = []
            for w in roots_mod(q, N_):
                # is el infinite at the prime (q, z - w)?  el = el0 / q with el0 q-integral
                el0 = [c * q for c in el]
                val = sum((c.numerator % q) * pow(c.denominator, q - 2, q) * pow(w, j, q) for j, c in enumerate(el0)) % q
                at_inf = (val != 0)
                if name == "b":
                    kd = realizable_mod_q(S1, S2, S3, M_, q, w, degQ)
                else:
                    kd = realizable_mod_q(S1, S2, S3, M_, q, w, degQ, degR)
                res.append((at_inf, kd))
            n_inf = sum(1 for a, _ in res if a)
            agree = all((kd > 0) == a for a, kd in res)
            print(f"  primes above {q}: {name} is infinite at {n_inf} of 16; the degenerate F_{q} "
                  f"system ({name} -> inf) is solvable exactly at those primes: {agree}  {res}")


if __name__ == "__main__":
    main()
