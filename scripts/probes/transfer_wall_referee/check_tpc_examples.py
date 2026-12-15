"""Referee check of the extremal examples of transfer-point-counting.md (E1, E2, E5), the
mu_16 cubic used by transfer-identities.md section 6, and the constant kappa that each example
forces in a bound of shape  #(W cap mu_n^2) <= (kappa n^2 r^2 chi)^(1/3).

Exact arithmetic in Z[zeta_N] for the point counts; char-0 branching data are certified by
reduction modulo a large prime q = 1 mod 16 (squarefree / distinct mod q implies the same in
characteristic 0, since reduction can only merge roots).
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from rt_lib import (Cyc, char0_dependent, is_prime, element_of_order, from_roots, pmul,
                    pderiv, psub, peval, pscale, ptrim)


def pnormalize(a, q):
    a = [x % q for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pdivmod(a, b, q):
    a = pnormalize(a, q)
    b = pnormalize(b, q)
    if len(a) < len(b):
        return [0], a
    inv = pow(b[-1], q - 2, q)
    out = [0] * (len(a) - len(b) + 1)
    a = list(a)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] * inv % q
        out[i] = c
        for j, y in enumerate(b):
            a[i + j] = (a[i + j] - c * y) % q
    return out, pnormalize(a[:len(b) - 1] or [0], q)


def pgcd(a, b, q):
    a, b = pnormalize(a, q), pnormalize(b, q)
    while b != [0]:
        _, r = pdivmod(a, b, q)
        a, b = b, r
    return a


def presultant(a, b, q):
    """resultant of a, b over F_q via Euclid."""
    a, b = pnormalize(a, q), pnormalize(b, q)
    if a == [0] or b == [0]:
        return 0
    res = 1
    while True:
        da, db = len(a) - 1, len(b) - 1
        if db == 0:
            return res * pow(b[0], da, q) % q
        _, r = pdivmod(a, b, q)
        r = pnormalize(r, q)
        if r == [0]:
            return 0
        dr = len(r) - 1
        # Res(a,b) = (-1)^(da db) lc(b)^(da - dr) Res(b, r)
        res = res * pow(-1, da * db, q) * pow(b[-1], da - dr, q) % q
        a, b = b, r


def interpolate(xs, ys, q):
    n = len(xs)
    coeffs = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if j != i:
                num = pmul(num, [(-xs[j]) % q, 1], q)
                den = den * (xs[i] - xs[j]) % q
        c = ys[i] * pow(den, q - 2, q) % q
        for k in range(len(num)):
            coeffs[k] = (coeffs[k] + c * num[k]) % q
    return coeffs


def branching_data(N, A, B, q):
    """Wronskian degree / squarefreeness and distinctness of critical values mod q."""
    h = element_of_order(N, q)
    ZA = from_roots([pow(h, a, q) for a in A], q)
    ZB = from_roots([pow(h, b, q) for b in B], q)
    W = psub(pmul(ZA, pderiv(ZB, q), q), pmul(pderiv(ZA, q), ZB, q), q)
    W = pnormalize(W, q)
    sqf = pgcd(W, pderiv(W, q), q) == [1] or len(pgcd(W, pderiv(W, q), q)) == 1
    degW = len(W) - 1
    # R(t) = Res_X(W, Z_A - t Z_B), degree degW in t
    ts = list(range(1, degW + 2))
    vals = [presultant(W, psub(ZA, pscale(ZB, t, q), q), q) for t in ts]
    R = pnormalize(interpolate(ts, vals, q), q)
    Rsqf = len(pgcd(R, pderiv(R, q), q)) == 1
    phi0 = ZA[0] * pow(ZB[0], q - 2, q) % q
    phiinf = 1
    return dict(degW=degW, W_squarefree=sqf, deg_R=len(R) - 1, critical_values_distinct=Rsqf,
                phi0_not_critical=peval(R, phi0, q) != 0, phiinf_not_critical=peval(R, phiinf, q) != 0,
                phi0_ne_phiinf=phi0 != phiinf,
                e_inf=d_minus_deg(ZA, ZB, q), e_0=None)


def d_minus_deg(ZA, ZB, q):
    U = pnormalize(psub(ZA, ZB, q), q)
    return (len(ZA) - 1) - (len(U) - 1)


def point_count(N, A, B):
    """#{(x,y) in mu_N^2, x != y, phi(x) = phi(y)} exactly in Z[zeta_N]."""
    cy = Cyc(N)
    LA, LB = cy.locator(A), cy.locator(B)

    def val(L, e):
        z = cy.root(e)
        acc = cy.zero()
        zp = cy.one()
        for c in L:
            acc = cy.add(acc, cy.mul(c, zp))
            zp = cy.mul(zp, z)
        return acc
    VA = [val(LA, e) for e in range(N)]
    VB = [val(LB, e) for e in range(N)]
    cnt = 0
    extra = []
    full = set(A) | set(B)
    for x in range(N):
        for y in range(N):
            if x != y:
                dlt = cy.sub(cy.mul(VA[x], VB[y]), cy.mul(VA[y], VB[x]))
                if cy.is_zero(dlt):
                    cnt += 1
    return cnt


def kappa_needed(P, n, r, chi):
    return Fraction(P ** 3, n * n * r * r * chi)


if __name__ == '__main__':
    q = 2 ** 61
    q = q - q % 16 + 1
    while not is_prime(q):
        q += 16
    print('auxiliary prime q =', q)
    rows = []
    # ---- E1 on mu_8
    cy8 = Cyc(8)
    E1 = ([0, 1], [2, 6], [3, 4])
    print('E1 char-0 dependent:', char0_dependent(cy8, *E1))
    P1 = point_count(8, E1[0], E1[1])
    print('E1 point count P(W_1) =', P1, '(expected 6; then P(W_m) = 6 m^2 by pullback)')
    bd = branching_data(8, E1[0], E1[1], q)
    print('E1 branching:', bd)
    # W_1 = graph of the deck involution: genus 0, |S| = 4 if no critical/zero/pole collisions
    rows.append(('E1 pullback (r = m, n = 8m)', P1, 8, 1, 2))
    # ---- E2 on mu_16, two classes
    cy16 = Cyc(16)
    for E2 in (([0, 1, 2, 9], [3, 11, 12, 14], [4, 6, 7, 15]), ([0, 1, 6, 9], [4, 7, 10, 15], [5, 8, 13, 14])):
        print('E2', E2, 'char-0 dependent:', char0_dependent(cy16, *E2))
        P2 = point_count(16, E2[0], E2[1])
        bd = branching_data(16, E2[0], E2[1], q)
        print('   P(C) =', P2, ' branching:', bd)
        # simple branching, 6 branch points -> monodromy S_4, C irreducible genus 4;
        # |S| = 4(d-1) = 12 when e_0 = e_inf = 1, phi(0) != phi(inf), both non-critical
        rows.append((f'E2 {E2[0]}', P2, 16, 3, 18))
    # ---- cubic pencils on mu_16 (the three dihedral classes of the referee census)
    for cub in (([0, 1, 8], [2, 9, 10], [3, 5, 7]), ([0, 1, 8], [6, 9, 14], [7, 11, 13]),
                ([0, 3, 8], [5, 9, 15], [6, 11, 14])):
        Pc = point_count(16, cub[0], cub[1])
        bd = branching_data(16, cub[0], cub[1], q)
        print('cubic', cub, 'char-0:', char0_dependent(cy16, *cub), 'P(C) =', Pc, 'branching:', bd)
        rows.append((f'cubic {cub[0]}', Pc, 16, 2, 8))
    # ---- E5 on mu_8: F(x, Y) = (1 + z x^2) Y^2 - (z + z^3) x Y + (z^3 - x^2)
    z = cy8.root(1)
    sat = True
    for xe in range(8):
        x = cy8.root(xe)
        x2 = cy8.mul(x, x)
        a2 = cy8.add(cy8.one(), cy8.mul(z, x2))
        a1 = cy8.neg(cy8.mul(cy8.add(z, cy8.root(3)), x))
        a0 = cy8.sub(cy8.root(3), x2)
        roots = []
        for ye in range(8):
            y = cy8.root(ye)
            val = cy8.add(cy8.add(cy8.mul(a2, cy8.mul(y, y)), cy8.mul(a1, y)), a0)
            if cy8.is_zero(val):
                roots.append(ye)
        if len(roots) != 2 or cy8.is_zero(a2):
            sat = False
    print('E5 saturated on mu_8 (two distinct roots in mu_8 for every x in mu_8):', sat)
    # discriminant in Y, Delta(x) = (z+z^3)^2 x^2 - 4 (1 + z x^2)(z^3 - x^2), squarefree mod q
    h8 = element_of_order(8, q)
    zz = h8
    c1 = (zz + pow(zz, 3, q)) % q
    Delta = psub(pmul([0, 0, c1 * c1 % q], [1], q), pscale(pmul([1, 0, zz], [pow(zz, 3, q), 0, q - 1], q), 4, q), q)
    Delta = pnormalize(Delta, q)
    print('E5 discriminant degree', len(Delta) - 1, 'squarefree mod q:', len(pgcd(Delta, pderiv(Delta, q), q)) == 1,
          ' Delta(0) != 0:', Delta[0] != 0)
    rows.append(('E5 (not a pencil component; universal bounds only)', 16, 8, 2, 8))
    print()
    print('kappa forced by each example in  P <= (kappa n^2 r^2 chi)^(1/3):  kappa >= P^3/(n^2 r^2 chi)')
    for name, P, n, r, chi in rows:
        k = kappa_needed(P, n, r, chi)
        print(f'   {name}: P={P}, n={n}, r={r}, chi={chi}: kappa >= {k} = {float(k):.4f};'
              f'  P/(n r) = {Fraction(P, n * r)}, chi/(n r) = {Fraction(chi, n * r)}')
    print('production threshold (transfer-identities, worst case r = d - 1): 27 d^3/(2 n^2 (d-1)) -> 27/32 =', 27 / 32)
