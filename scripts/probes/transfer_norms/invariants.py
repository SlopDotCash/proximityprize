"""Invariants of a split pencil (A,B,C) (exponent sets) on mu_n in F_p.

e_inf, e_0      ramification indices of phi = Z_A/Z_B at X = infinity, X = 0
case            'I' (products g^{s_i} pairwise distinct) or 'II' (all equal)
alpha           Z_C = alpha Z_A + (1-alpha) Z_B
lam_check       in case I: alpha == (g^{s_C}-g^{s_B})/(g^{s_A}-g^{s_B})   (cyclotomic cross ratio)
nu              nu_+ = (z^{sB}-z^{sC}) pi_A + (z^{sC}-z^{sA}) pi_B + (z^{sA}-z^{sB}) pi_C in Z[zeta]
J_nu            {k odd : nu_+ in P_{g^k}}  (P_h = (p, zeta - h))
T               {k odd : (kA,kB,kC) is again a split pencil in F_p}
theta (case II) theta = c*conj(a) - conj(c)*a, a = pi_A - pi_B, c = pi_C - pi_B
"""
from common import *

def pencil_coeffs(p, n, g, A, B, C):
    pts = [pow(g, e, p) for e in range(n)]
    ZA = poly_from_roots_p([pts[a] for a in A], p)
    ZB = poly_from_roots_p([pts[b] for b in B], p)
    ZC = poly_from_roots_p([pts[c] for c in C], p)
    return pts, ZA, ZB, ZC

def solve_alpha(ZA, ZB, ZC, p):
    u = [(x - y) % p for x, y in zip(ZA, ZB)]
    w = [(x - y) % p for x, y in zip(ZC, ZB)]
    for i in range(len(u)):
        if u[i]:
            al = w[i] * pow(u[i], p - 2, p) % p
            assert all((al * ui - wi) % p == 0 for ui, wi in zip(u, w)), "not a pencil"
            return al
    raise ValueError

def is_pencil_p(p, n, g, A, B, C):
    pts, ZA, ZB, ZC = pencil_coeffs(p, n, g, A, B, C)
    u = [(x - y) % p for x, y in zip(ZA, ZB)]
    w = [(x - y) % p for x, y in zip(ZC, ZB)]
    piv = next((i for i in range(len(u)) if u[i]), None)
    if piv is None:
        return False
    return all((u[piv] * w[j] - u[j] * w[piv]) % p == 0 for j in range(len(u)))

def ram_inf(ZA, ZB, p, d):
    diff = [(x - y) % p for x, y in zip(ZA, ZB)]
    return d - deg(diff, p)

def ram_0(ZA, ZB, p):
    a0, b0 = ZA[0], ZB[0]
    h = [(x * b0 - a0 * y) % p for x, y in zip(ZA, ZB)]
    return ord0(h, p)

def nu_plus(cyc, A, B, C):
    n = cyc.n
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    piA, piB, piC = cyc.from_exps(A), cyc.from_exps(B), cyc.from_exps(C)
    t1 = cyc.mul(cyc.sub(cyc.mono(sB), cyc.mono(sC)), piA)
    t2 = cyc.mul(cyc.sub(cyc.mono(sC), cyc.mono(sA)), piB)
    t3 = cyc.mul(cyc.sub(cyc.mono(sA), cyc.mono(sB)), piC)
    return cyc.add(cyc.add(t1, t2), t3)

def theta_elt(cyc, A, B, C):
    a = cyc.sub(cyc.from_exps(A), cyc.from_exps(B))
    c = cyc.sub(cyc.from_exps(C), cyc.from_exps(B))
    return cyc.sub(cyc.mul(c, cyc.sigma(a, -1)), cyc.mul(cyc.sigma(c, -1), a))

def vp(x, p):
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p; v += 1
    return v

def invariants(p, n, g, A, B, C, cyc=None, want_T=True):
    if cyc is None:
        cyc = Cyc(n)
    d = len(A)
    pts, ZA, ZB, ZC = pencil_coeffs(p, n, g, A, B, C)
    al = solve_alpha(ZA, ZB, ZC, p)
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    prods = {sA, sB, sC}
    case = 'I' if len(prods) == 3 else ('II' if len(prods) == 1 else 'mixed?!')
    lam_ok = None
    if case == 'I':
        gA, gB, gC = pow(g, sA, p), pow(g, sB, p), pow(g, sC, p)
        lam_ok = (al * (gA - gB) - (gC - gB)) % p == 0
    einf = ram_inf(ZA, ZB, p, d)
    e0 = ram_0(ZA, ZB, p)
    nu = nu_plus(cyc, A, B, C)
    nu0 = cyc.is_zero(nu)
    Jnu = [k for k in range(1, n, 2) if cyc.evalp(nu, pow(g, k, p), p) == 0]
    Nnu = None if nu0 else cyc.norm(nu)
    th = theta_elt(cyc, A, B, C)
    th0 = cyc.is_zero(th)
    Jth = [k for k in range(1, n, 2) if cyc.evalp(th, pow(g, k, p), p) == 0]
    T = None
    if want_T:
        T = [k for k in range(1, n, 2) if is_pencil_p(p, n, g, tuple(k * a % n for a in A), tuple(k * b % n for b in B), tuple(k * c % n for c in C))]
    # small rational alpha?
    small_rat = None
    for den in range(1, 13):
        num = al * den % p
        if num > p // 2:
            num -= p
        if abs(num) <= 12:
            small_rat = (num, den); break
    return dict(d=d, einf=einf, e0=e0, case=case, alpha=al, lam_cyclotomic=lam_ok, small_rational_alpha=small_rat,
                nu_zero_char0=nu0, J_nu=Jnu, N_nu=Nnu, vp_N_nu=(None if nu0 else vp(abs(Nnu), p)),
                theta_zero_char0=th0, J_theta=Jth, T=T, sums=(sA, sB, sC))
