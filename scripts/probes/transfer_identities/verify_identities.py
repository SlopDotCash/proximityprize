"""Exact verification of the identities (I1), (I2), the odd cross-Wronskian Omega, and the
Galois-stabiliser test, on every pencil of a census file (F_p arithmetic).

usage: python3 verify_identities.py N d p rawfile [max]
rawfile = output of enum_pencils (header + hex masks).
"""
import math
import sys
from pencil_lib import gen_mu, locator_p, mask_to_set, char0_pencil


def padd(a, b, p):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]


def pscale(a, c, p):
    return [x * c % p for x in a]


def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def pder(a, p):
    return [(i * a[i]) % p for i in range(1, len(a))] or [0]


def peval(a, x, p):
    r = 0
    for c in reversed(a):
        r = (r * x + c) % p
    return r


def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pneg_x(a, p):  # a(-X)
    return [(c if i % 2 == 0 else -c) % p for i, c in enumerate(a)]


def interp_mu(vals, pts, N, p):
    """interpolation polynomial (deg < N) of x -> vals on mu_N: coeff_j = (1/N) sum f(x) x^{-j}."""
    invN = pow(N, p - 2, p)
    coef = []
    for j in range(N):
        s = 0
        for f, x in zip(vals, pts):
            if f:
                s += f * pow(x, (N - j) % N, p)
        coef.append(s % p * invN % p)
    return coef


def check(N, d, p, masks, g):
    pts = [pow(g, i, p) for i in range(N)]
    S = [mask_to_set(m, N) for m in masks]
    Dset = [i for i in range(N) if all(not (m >> i & 1) for m in masks)]
    ZA, ZB, ZC = (locator_p([pts[i] for i in s], p) for s in S)
    ZD = locator_p([pts[i] for i in Dset], p)
    # alpha, beta with ZC = alpha ZA + beta ZB, alpha + beta = 1
    U = [(ZB[k] - ZA[k]) % p for k in range(d + 1)]
    V = [(ZC[k] - ZA[k]) % p for k in range(d + 1)]
    t = max(k for k in range(d) if U[k])
    beta = V[t] * pow(U[t], p - 2, p) % p
    alpha = (1 - beta) % p
    ok_pencil = all((V[k] - beta * U[k]) % p == 0 for k in range(d + 1))
    res = {"pencil": ok_pencil}
    # Wronskian
    W = ptrim(padd(pmul(ZA, pder(ZB, p), p), pscale(pmul(pder(ZA, p), ZB, p), p - 1, p), p))
    res["degW"] = len(W) - 1
    # (I1): x W Z_B Z_D = -N/beta on A, +N/beta on C, 0 on B u D
    HB = pmul([0, 1], pmul(W, pmul(ZB, ZD, p), p), p)
    ib = pow(beta, p - 2, p)
    want = []
    for i in range(N):
        if i in S[0]:
            want.append((-N * ib) % p)
        elif i in S[2]:
            want.append((N * ib) % p)
        else:
            want.append(0)
    got = [peval(HB, pts[i], p) for i in range(N)]
    res["I1_values"] = (got == want)
    res["I1_poly_is_interpolant"] = (ptrim(HB) == ptrim(interp_mu(want, pts, N, p)))
    # (I2): e_inf = min{k>=1: e_k not all equal}; p_j(C) = alpha p_j(A) + beta p_j(B) for j < 2 e_inf
    einf = next(k for k in range(1, d + 1) if not (ZA[d - k] == ZB[d - k] == ZC[d - k]))
    # e_0 via reciprocal sets
    rec = lambda s: [(-i) % N for i in s]
    ZAr, ZBr, ZCr = (locator_p([pts[i] for i in rec(s)], p) for s in S)
    e0 = next(k for k in range(1, d + 1) if not (ZAr[d - k] == ZBr[d - k] == ZCr[d - k]))
    psum = lambda s, j: sum(pow(pts[i], j % N, p) for i in s) % p
    I2 = all((psum(S[2], j) - alpha * psum(S[0], j) - beta * psum(S[1], j)) % p == 0 for j in range(1, 2 * einf))
    I2_first_fail = next((j for j in range(1, N) if (psum(S[2], j) - alpha * psum(S[0], j) - beta * psum(S[1], j)) % p), None)
    res.update({"e_inf": einf, "e_0": e0, "I2": I2, "I2_first_fail": I2_first_fail})
    # Omega = ZA(X)ZB(-X) - ZA(-X)ZB(X): odd, deg <= 2d-1, Omega_AC = beta*Omega
    Om = ptrim(padd(pmul(ZA, pneg_x(ZB, p), p), pscale(pmul(pneg_x(ZA, p), ZB, p), p - 1, p), p))
    OmAC = ptrim(padd(pmul(ZA, pneg_x(ZC, p), p), pscale(pmul(pneg_x(ZA, p), ZC, p), p - 1, p), p))
    res["Omega_odd"] = all(c == 0 for i, c in enumerate(Om) if i % 2 == 0)
    res["Omega_deg"] = len(Om) - 1
    res["Omega_AC_eq_beta_Omega"] = (OmAC == ptrim(pscale(Om, beta, p)))
    roots = [i for i in range(N) if peval(Om, pts[i], p) == 0]
    same = [i for i in range(N) for s in S if i in s and (i + N // 2) % N in s]
    res["Omega_roots_mu"] = len(roots)
    res["antipodal_same_fibre"] = len(same)
    # Galois stabiliser: which odd t give a pencil (tA, tB, tC) in F_p
    stab = []
    for tt in range(1, N, 2):
        T = [[(tt * i) % N for i in s] for s in S]
        Z = [locator_p([pts[i] for i in s], p) for s in T]
        U2 = [(Z[1][k] - Z[0][k]) % p for k in range(d + 1)]
        V2 = [(Z[2][k] - Z[0][k]) % p for k in range(d + 1)]
        t2 = max(k for k in range(d) if U2[k])
        b2 = V2[t2] * pow(U2[t2], p - 2, p) % p
        if all((V2[k] - b2 * U2[k]) % p == 0 for k in range(d + 1)):
            stab.append(tt)
    res["galois_stab"] = stab
    return res


if __name__ == "__main__":
    # A max of 0 (or less) verified no pencil at all and exited 0, a
    # header-only census file did the same, and extra arguments were
    # dropped. The arithmetic is over F_p with mu_N, so p must be a
    # prime 1 mod N and three disjoint d-fibres must fit in mu_N.
    if not 5 <= len(sys.argv) <= 6:
        sys.exit("usage: verify_identities.py N d p rawfile [max]")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4] + sys.argv[5:]):
        sys.exit("usage: verify_identities.py N d p rawfile [max]")
    try:
        N, d, p = map(int, sys.argv[1:4])
        mx = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
    except ValueError:
        sys.exit(f"N, d, p and max must be integers, got {sys.argv[1:]!r}")
    if d < 1 or 3 * d > N:
        sys.exit(f"need 1 <= d and 3d <= N for three disjoint fibres, got N={N} d={d}")
    if N & (N - 1):
        sys.exit("N must be a power of two for gen_mu and the cyclotomic basis")
    if mx <= 0:
        sys.exit("max must be positive: a non-positive max verifies no pencils")
    if p < 2 or p % N != 1 or any(p % f == 0 for f in range(2, math.isqrt(p) + 1)):
        sys.exit(f"p must be a prime congruent to 1 mod N, got p={p} N={N}")
    try:
        with open(sys.argv[4], encoding="utf-8") as census:
            raw = census.read().strip().splitlines()
    except (OSError, UnicodeError) as error:
        sys.exit(f"cannot read census file {sys.argv[4]!r}: {error}")
    if len(raw) < 2 or not raw[1].strip():
        sys.exit("census file has no pencil lines to verify")
    g = gen_mu(N, p)
    if [x for x in raw[0].split() if x.startswith("g=")] != [f"g={g}"]:
        sys.exit(f"census header {raw[0]!r} does not name the generator g={g}")
    for line_no, ln in enumerate(raw[1:1 + mx], 2):
        try:
            masks = tuple(int(x, 16) for x in ln.split())
        except ValueError:
            sys.exit(f"census line {line_no} contains a non-hexadecimal mask")
        if (len(masks) != 3
                or any(m < 0 or m.bit_length() > N or m.bit_count() != d for m in masks)
                or (masks[0] | masks[1] | masks[2]).bit_count() != 3 * d):
            sys.exit(f"census line {line_no} must give three disjoint {d}-element fibres in mu_{N}")
        r = check(N, d, p, masks, g)
        if not r["pencil"]:
            sys.exit(f"census line {line_no} does not give a pencil over F_{p}")
        c0 = char0_pencil(N, *[mask_to_set(m, N) for m in masks])
        print(ln, "char0" if c0 else "modp", r)
