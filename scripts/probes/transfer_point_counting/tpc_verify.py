#!/usr/bin/env python3
"""Exact checks over F_p for the transfer point-counting report.

(1) Kummer pullbacks W_m = {y^m = sigma(x^m)} of the non-toric mu_8 involution:
    count points on mu_{8m}^2 (expect 6 m^2), and the genus/S data
    g = (m-1)^2, |S| = 4m, chi = 2 m^2 (from the ramification of y^m = sigma(x^m)).
(2) Identity (I1): x W Q S is constant on each split fibre (r = 3), value -n/(kappa prod(c_i-c_l)).
(3) Identity (I2): with e_inf the ramification at the point of the pencil over the lowest-degree
    member, sum_i w_i p_j(A_i) = 0 for 1 <= j < 2 e_inf (Lagrange weights w_i).
Usage: python3 tpc_verify.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: tpc_verify.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")
import itertools


def inv(a, p):
    return pow(a % p, p - 2, p)


def root_of_unity(N, p):
    for g in range(2, p):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            return z
    raise ValueError


# ---------- polynomial helpers (lists low -> high) ----------
def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])


def pscale(c, a, p):
    return trim([c * x % p for x in a])


def pmul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return trim(r)


def pdivmod(a, b, p):
    a = a[:]
    q = [0] * max(1, len(a) - len(b) + 1)
    ib = inv(b[-1], p)
    while len(a) >= len(b) and any(a):
        c = a[-1] * ib % p
        k = len(a) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            a[i + k] = (a[i + k] - c * y) % p
        trim(a)
        if len(a) < len(b):
            break
        if a == [0]:
            break
    return trim(q), trim(a)


def pder(a, p):
    return trim([i * a[i] % p for i in range(1, len(a))]) if len(a) > 1 else [0]


def ev(a, x, p):
    v = 0
    for c in reversed(a):
        v = (v * x + c) % p
    return v


def locator(roots, p):
    c = [1]
    for r in roots:
        c = pmul(c, [(-r) % p, 1], p)
    return c


# ---------- (1) Kummer pullbacks of the mu_8 involution ----------
def check_pullbacks():
    print("(1) W_m = {y^m = sigma(x^m)} on mu_{8m}^2")
    for m, p in [(1, 1000000009), (2, 998244353), (4, 998244353), (8, 998244353), (16, 998244353)]:
        assert (p - 1) % (8 * m) == 0
        w = root_of_unity(8 * m, p)
        z = pow(w, m, p)  # primitive 8th root
        # sigma swaps z^0<->z^1, z^2<->z^6, z^3<->z^4 ; build through 3 point images
        xs = [1, z, pow(z, 2, p)]
        ys = [z, 1, pow(z, 6, p)]
        rows = [[x, 1, (-x * y) % p, (-y) % p] for x, y in zip(xs, ys)]

        def det3(M):
            return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                    - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                    + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % p
        k = [((-1) ** j) * det3([[r[i] for i in range(4) if i != j] for r in rows]) % p for j in range(4)]
        a, b, c, d = k

        def sigma(s):
            den = (c * s + d) % p
            return None if den == 0 else (a * s + b) * inv(den, p) % p
        assert sigma(pow(z, 3, p)) == pow(z, 4, p)  # third pair holds: genuine split pencil
        mu = [pow(w, i, p) for i in range(8 * m)]
        mus = set(mu)
        P = 0
        for x in mu:
            s = sigma(pow(x, m, p))
            if s is None:
                continue
            # number of y in mu_{8m} with y^m = s: m if s in mu_8 (as all m-th roots lie in mu_{8m})
            if pow(s, 8, p) == 1:
                P += m
        toric = (b == 0 and c == 0) or (a == 0 and d == 0)
        s0, sinf = (b * inv(d, p) % p if d else None), (a * inv(c, p) % p if c else None)
        print(f"  m={m:2d} p={p}: P={P} (6m^2={6*m*m}), non-toric={not toric}, "
              f"sigma(0)={'inf' if s0 is None else ('0' if s0 == 0 else 'finite')}, "
              f"sigma(inf)={'inf' if sinf is None else ('0' if sinf == 0 else 'finite')}, "
              f"g=(m-1)^2={(m-1)**2}, |S|=4m={4*m}, chi=2m^2={2*m*m}, "
              f"Wronskian bound (2/3)n a+chi={(2/3)*8*m*m+2*m*m:.1f}")


# ---------- (2),(3) identities I1, I2 on split pencils ----------
def check_identities(N, p, A, B, C, gen=None):
    z = gen if gen is not None else root_of_unity(N, p)
    dom = [pow(z, i, p) for i in range(N)]
    ZA, ZB, ZC = (locator([dom[e] for e in S], p) for S in (A, B, C))
    d = len(A)
    # find alpha, beta with ZC = alpha ZA + beta ZB  (compare two coefficients, verify all)
    # solve using coefficients of degree d-1 and d-2 differences
    # ZC - ZA = beta (ZB - ZA) when alpha + beta = 1 (monic)
    DA = padd(ZB, pscale(p - 1, ZA, p), p)
    DC = padd(ZC, pscale(p - 1, ZA, p), p)
    i0 = max(i for i, v in enumerate(DA) if v)
    beta = DC[i0] * inv(DA[i0], p) % p
    alpha = (1 - beta) % p
    assert padd(ZC, pscale(p - 1, padd(pscale(alpha, ZA, p), pscale(beta, ZB, p), p), p), p) == [0], "not a pencil"
    # basis P = ZA, Q = ZA + ZB : members P - c Q with c1 = 0 (A), c2 = 1 (B up to sign), c3 for C
    P = ZA
    Q = padd(ZA, ZB, p)
    # ZB = Q - P = -(P - 1*Q);  ZC = alpha P + beta (Q - P) = (alpha-beta) P + beta Q = (alpha-beta)(P - c3 Q)
    c3 = (-beta) * inv((alpha - beta) % p, p) % p
    cs = [0, 1, c3]
    F = [padd(P, pscale(p - c, Q, p), p) for c in cs]
    W = padd(pmul(P, pder(Q, p), p), pscale(p - 1, pmul(pder(P, p), Q, p), p), p)
    Xn1 = [p - 1] + [0] * (N - 1) + [1]
    prodF = pmul(pmul(F[0], F[1], p), F[2], p)
    S, rem = pdivmod(Xn1, prodF, p)
    assert rem == [0]
    E = pmul(pmul(pmul([0, 1], W, p), Q, p), S, p)
    ok1 = True
    for i, Sset in enumerate((A, B, C)):
        vals = {ev(E, dom[e], p) for e in Sset}
        expect = (p - N) % p
        for l in range(3):
            if l != i:
                expect = expect * inv((cs[i] - cs[l]) % p, p) % p
        ok1 &= (len(vals) == 1 and vals == {expect})
    rest = [e for e in range(N) if e not in set(A) | set(B) | set(C)]
    ok1 &= all(ev(E, dom[e], p) == 0 for e in rest)
    # (I2): e_inf = ramification of the pencil member of lowest degree; normalise that member to be
    # "over infinity": the pencil is {M + t L} with L of minimal degree d - e_inf.
    best = None
    # members are combinations of ZA, ZB; the lowest degree member is ZA - ZB up to scaling
    # only if leading terms cancel: it is the unique member of degree < d (both monic).
    Lmin = padd(ZA, pscale(p - 1, ZB, p), p)
    e_inf = d - (len(Lmin) - 1)
    # three split fibres A,B,C: values of t in ZX = ZA + t*Lmin*(...)?  Write each monic member as
    # ZA - t Lmin:  ZA -> t=0 ; ZB = ZA - 1*Lmin -> t=1 ; ZC = ZA - beta*Lmin  (since ZC-ZA=beta(ZB-ZA))
    ts = [0, 1, beta]
    w = []
    for i in range(3):
        x = 1
        for l in range(3):
            if l != i:
                x = x * inv((ts[i] - ts[l]) % p, p) % p
        w.append(x)
    sums = []
    for j in range(1, 2 * e_inf + 2):
        s = 0
        for wi, Sset in zip(w, (A, B, C)):
            s = (s + wi * sum(pow(dom[e], j, p) for e in Sset)) % p
        sums.append(s)
    ok2 = all(s == 0 for s in sums[:2 * e_inf - 1])
    first_nonzero = next((j + 1 for j, s in enumerate(sums) if s), None)
    return ok1, e_inf, ok2, first_nonzero


def main():
    check_pullbacks()
    print("(2)/(3) identities I1 and I2")
    cases = [
        (16, 1000000033, (0, 1, 2, 9), (3, 11, 12, 14), (4, 6, 7, 15), None),
        (16, 1000000033, (0, 1, 6, 9), (4, 7, 10, 15), (5, 8, 13, 14), None),
        (16, 1000000033, (0, 1, 8, 9), (2, 6, 10, 14), (3, 4, 11, 12), None),
        (16, 1000000033, (0, 1, 8), (2, 9, 10), (3, 5, 7), None),
        (32, 97, (3, 4, 17, 19, 21, 24, 25), (2, 11, 14, 22, 23, 28, 31), (0, 5, 6, 12, 18, 27, 30), 28),
    ]
    for N, p, A, B, C, g in cases:
        # the mu_16 classes were found with the generator chosen by root_of_unity(N, p)
        print(f"  N={N} p={p} A={A}:", check_identities(N, p, A, B, C, g))


if __name__ == "__main__":
    main()
