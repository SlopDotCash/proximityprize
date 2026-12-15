"""Independent referee check of the eight certificates of transfer-identities.md (section 3.3)
plus the invariants that transfer-norms.md attaches to accidental pencils.

Run: timeout 1200 nice -n 10 python3 check_certificates.py
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
from rt_lib import (is_prime, order_mod, from_roots, peval, pderiv, psub, pmul, pscale,
                    pencil_alpha, is_pencil_exps, Cyc, char0_dependent, vp, factor_small)

# exponent sets copied from transfer-identities.md section 3.3 (data, re-verified here)
CERTS = [
    (64, 193, 125, [6, 14, 18, 20, 27, 36, 38, 41, 45, 49, 62],
     [2, 15, 19, 23, 26, 28, 37, 44, 46, 50, 58], [0, 4, 10, 11, 13, 30, 34, 51, 53, 54, 60], (49, 145)),
    (64, 257, 81, [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52],
     [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63], [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62], None),
    (64, 449, 391, [5, 16, 19, 20, 21, 26, 27, 49, 53, 55, 62],
     [2, 9, 11, 15, 37, 38, 43, 44, 45, 48, 59], [1, 8, 12, 25, 29, 32, 35, 39, 52, 56, 63], None),
    (64, 193, 125, [1, 6, 11, 18, 19, 20, 21, 27, 28, 35, 50, 55, 60, 62],
     [2, 4, 9, 14, 29, 36, 37, 43, 44, 45, 46, 53, 58, 63],
     [0, 3, 8, 13, 16, 23, 24, 32, 40, 41, 48, 51, 56, 61], (177, 17)),
    (32, 193, 185, [0, 3, 7, 10, 11, 12, 16], [14, 18, 19, 20, 23, 27, 30], [1, 2, 9, 21, 28, 29, 31], None),
    (32, 257, 136, [0, 4, 6, 8, 10, 12, 16], [2, 5, 7, 15, 17, 19, 26], [1, 9, 11, 14, 22, 29, 31], None),
    (32, 353, 294, [0, 2, 4, 12, 15, 21, 24], [1, 6, 9, 13, 20, 26, 28], [3, 8, 10, 16, 23, 27, 30], None),
    (32, 97, 28, [6, 8, 10, 13, 15, 27], [5, 17, 19, 22, 24, 26], [0, 1, 4, 16, 28, 31], None),
]


def inv(a, p):
    return pow(a % p, p - 2, p)


def ram_inf(ZA, ZB, d, p):
    U = psub(ZA, ZB, p)
    deg = max((i for i, c in enumerate(U) if c), default=-1)
    return d - deg, U[deg]


def reciprocal_monic(Z, d, p):
    # X^d Z(1/X) / Z(0)
    rev = list(reversed(Z))
    c0 = Z[0]
    return [x * inv(c0, p) % p for x in rev]


def power_sum(pts, j, p):
    return sum(pow(x, j % (p - 1), p) for x in pts) % p


def lagrange_sums(fibres, cvals, jmax, p, sign=1):
    """S_j = sum_i w_i p_{sign*j}(fibre_i), w_i = prod_{l != i} (c_i - c_l)^{-1}."""
    r = len(cvals)
    w = []
    for i in range(r):
        prod = 1
        for l in range(r):
            if l != i:
                prod = prod * (cvals[i] - cvals[l]) % p
        w.append(inv(prod, p))
    out = []
    for j in range(1, jmax + 1):
        s = 0
        for wi, F in zip(w, fibres):
            s = (s + wi * power_sum(F, sign * j, p)) % p
        out.append(s)
    return out


def check(cert):
    n, p, g, A, B, C, given = cert
    d = len(A)
    out = {}
    out['p_prime'] = is_prime(p)
    out['n|p-1'] = (p - 1) % n == 0
    out['ord_g'] = order_mod(g, n, p)
    out['sizes'] = (len(A), len(B), len(C))
    out['disjoint'] = len(set(A) | set(B) | set(C)) == 3 * d and all(0 <= x < n for x in A + B + C)
    pts = {S: [pow(g, x, p) for x in X] for S, X in (('A', A), ('B', B), ('C', C))}
    ZA, ZB, ZC = (from_roots(pts[S], p) for S in 'ABC')
    al = pencil_alpha(ZA, ZB, ZC, p)
    out['Fp_pencil'] = al is not None
    if al is None:
        return out
    be = (1 - al) % p
    out['alpha,beta'] = (al, be)
    if given is not None:
        out['given_alpha_beta_ok'] = (al, be) == given
    cy = Cyc(n)
    out['char0_dependent'] = char0_dependent(cy, A, B, C)
    half = n // 2
    out['antipodal_fibres'] = [set((x + half) % n for x in X) == set(X) for X in (A, B, C)]
    par = [set(x % 2 for x in X) for X in (A, B, C)]
    out['single_parity_fibres'] = [len(s) == 1 for s in par]
    allpar = set(x % 2 for x in A + B + C)
    out['one_coset_mu_n/2'] = len(allpar) == 1
    # antipodal coincidences: x and x + n/2 in the same fibre
    co = sum(1 for X in (A, B, C) for x in X if (x + half) % n in X)
    out['antipodal_coincidences'] = co
    out['coinc<=2d-2'] = co <= 2 * d - 2
    # ramification
    e_inf, lead = ram_inf(ZA, ZB, d, p)
    RA, RB = reciprocal_monic(ZA, d, p), reciprocal_monic(ZB, d, p)
    RC = reciprocal_monic(ZC, d, p)
    e_0, lead0 = ram_inf(RA, RB, d, p)
    out['e_inf,e_0'] = (e_inf, e_0)
    # Lemma 1 (products)
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    PA, PB, PC = pow(g, sA, p), pow(g, sB, p), pow(g, sC, p)
    distinct = len({PA, PB, PC}) == 3
    allequal = PA == PB == PC
    out['products_distinct_or_all_equal'] = distinct or allequal
    out['case'] = 'I' if distinct else ('II' if allequal else 'MIXED')
    if distinct:
        out['alpha_formula_ok'] = al == (PC - PB) * inv(PA - PB, p) % p
        # psi maps fibres to products: psi = (PB ZA - PA ZB)/(ZA - ZB)
        ok = True
        num = psub(pscale(ZA, PB, p), pscale(ZB, PA, p), p)
        den = psub(ZA, ZB, p)
        for S, X, PX in (('A', A, PA), ('B', B, PB), ('C', C, PC)):
            for x in pts[S]:
                if (peval(num, x, p) - PX * peval(den, x, p)) % p:
                    ok = False
        out['psi(S)=Pi(S)'] = ok
        out['psi(0)=0'] = peval(num, 0, p) == 0 and peval(den, 0, p) != 0
    # Galois stabiliser T and Prop 2 / Prop 5' (Case I)
    T = [k for k in range(1, n, 2)
         if is_pencil_exps([k * x % n for x in A], [k * x % n for x in B], [k * x % n for x in C], g, p)
         is not None]
    out['T'] = T
    out['sigma=1+n/2 in T'] = (1 + half) in T
    if distinct:
        eA, eB, eC = cy.elem_sym(A), cy.elem_sym(B), cy.elem_sym(C)
        zA, zB, zC = cy.root(sA), cy.root(sB), cy.root(sC)
        E = []
        for i in range(1, d):
            t1 = cy.mul(cy.sub(zA, zB), cy.sub(eC[i], eB[i]))
            t2 = cy.mul(cy.sub(zC, zB), cy.sub(eA[i], eB[i]))
            E.append(cy.sub(t1, t2))
        ginv = inv(g, p)
        out['E_i in P_g'] = all(cy.ev(e, g, p) == 0 for e in E)
        out['E_i in P_g^-1'] = all(cy.ev(e, ginv, p) == 0 for e in E)
        J = []
        for e in E:
            if cy.is_zero(e):
                J.append(set(range(1, n, 2)))
            else:
                J.append({k for k in range(1, n, 2) if cy.ev(e, pow(g, k, p), p) == 0})
        inter = set(range(1, n, 2))
        for s in J:
            inter &= s
        out["T = cap J(E_i)"] = sorted(inter) == T
        out['char0-zero levels'] = [i + 1 for i, e in enumerate(E) if cy.is_zero(e)]
        # nu_+ = E_1
        nu = E[0]
        Nnu = cy.norm(nu)
        out['v_p N(nu_+)'] = vp(Nnu, p)
        out['J(nu_+)'] = sorted(J[0])
        out['energy(nu_+)<=36d'] = (cy.energy(nu), 36 * d)
    # (I1)
    D = [x for x in range(n) if x not in set(A) | set(B) | set(C)]
    ZD = from_roots([pow(g, x, p) for x in D], p)
    W = psub(pmul(ZA, pderiv(ZB, p), p), pmul(pderiv(ZA, p), ZB, p), p)
    K = pmul(pmul([0, 1], W, p), pmul(ZB, ZD, p), p)
    degK = max((i for i, c in enumerate(K) if c), default=-1)
    nb = n * inv(be, p) % p
    ok = degK <= n - 1
    for S, X in (('A', A), ('B', B), ('C', C), ('D', D)):
        target = {'A': (-nb) % p, 'C': nb, 'B': 0, 'D': 0}[S]
        for x in X:
            if peval(K, pow(g, x, p), p) != target:
                ok = False
    out['(I1) holds'] = ok
    # (I2) at infinity: coordinate c with F_c = Z_B + c (Z_A - Z_B): c_A = 1, c_B = 0, c_C = alpha
    S_inf = lagrange_sums([pts['A'], pts['B'], pts['C']], [1, 0, al], 2 * e_inf, p, +1)
    out['(I2) inf: zero for j<2e'] = all(s == 0 for s in S_inf[:2 * e_inf - 1])
    out['(I2) inf: value at j=2e'] = S_inf[2 * e_inf - 1]
    out['(I2) inf: predicted e*g0^2'] = e_inf * lead * lead % p
    # at zero: reciprocal pencil Z_C* = al' Z_A* + (1-al') Z_B*
    al0 = pencil_alpha(RA, RB, RC, p)
    inv_pts = {S: [inv(x, p) for x in pts[S]] for S in 'ABC'}
    S_0 = lagrange_sums([inv_pts['A'], inv_pts['B'], inv_pts['C']], [1, 0, al0], 2 * e_0, p, +1)
    out['(I2) zero: zero for j<2e0'] = all(s == 0 for s in S_0[:2 * e_0 - 1])
    out['(I2) zero: value at 2e0 == e0*g0^2'] = (S_0[2 * e_0 - 1], e_0 * lead0 * lead0 % p)
    # span U = <Z_A(X), Z_B(X), Z_A(-X), Z_B(-X)>
    def negX(Z):
        return [(c if i % 2 == 0 else -c) % p for i, c in enumerate(Z)]
    rows = [ZA, ZB, negX(ZA), negX(ZB)]
    out['dim U'] = rank_mod(rows, p)
    return out


def rank_mod(rows, p):
    M = [list(r) for r in rows]
    rk = 0
    cols = len(M[0])
    for c in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * iv % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


if __name__ == '__main__':
    allok = True
    for cert in CERTS:
        n, p, g, A, B, C, _ = cert
        res = check(cert)
        print(f"== (n,d,p) = ({n},{len(A)},{p}) g={g}")
        for k, v in res.items():
            print(f"   {k}: {v}")
        crit = (res['p_prime'] and res['n|p-1'] and res['ord_g'] == n and res['disjoint']
                and res['Fp_pencil'] and res['char0_dependent'] is False
                and not any(res['antipodal_fibres']) and not res['one_coset_mu_n/2'])
        print('   CERTIFICATE VALID (F_p pencil, not char-0, no antipodal fibre, not one coset):', crit)
        allok &= crit
        sys.stdout.flush()
    print('ALL CERTIFICATES VALID:', allok)
