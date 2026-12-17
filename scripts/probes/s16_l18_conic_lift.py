#!/usr/bin/env python3
"""Lane 18: the Dickson pencil of domains  L_theta = { y + theta/y : y in mu_n }  (arXiv 2612.07795,
hyperbola lift) and the order-3 higher-MDS defect of the dimension-three Reed-Solomon code on it.

For x_y = y + theta/y one has  x_a - x_b = (a - b)(1 - theta/(ab)),  so the involution determinant
of three pairs {a_i, b_i} on L_theta is the cubic

   Delta(theta) = L * prod_{uv in lam} (1 - theta/(uv))  -  R * prod_{uv in rho} (1 - theta/(uv)),

   L = (a1-b2)(a2-b3)(a3-b1), lam = {a1 b2, a2 b3, a3 b1},
   R = (a1-b3)(a2-b1)(a3-b2), rho = {a1 b3, a2 b1, a3 b2},

with Delta(0) = L - R the determinant on mu_n itself and  Delta_3 = -(L - R)/(a1 b1 a2 b2 a3 b3).
mu_n is the fibre theta = 0;  x -> x^2 - 2 theta  maps L_theta two-to-one onto L_{theta^2}.

The probe measures, over F_p (p = 1 mod n), for all triples of pairwise disjoint pairs with one
pair through y = 1:
  (a) triples with Delta identically 0 (singular on every L_theta): compared with the family D
      (three antipodal pairs);
  (b) of the triples singular on mu_n (Delta_0 = 0), how many stay singular at a given theta;
  (c) triples singular at theta of degree 3 over F_p (Delta proportional to the minimal polynomial),
      for N(theta) in mu_n and not in mu_n;
  (d) for theta in F_p (so L_theta is a subset of F_p): number of singular triples for a sample
      of theta, and whether some theta has defect exactly D.
Usage: python3 s16_l18_conic_lift.py 16 32
"""
import sys, random
import numpy as np
from s16_l18_mds3_psweep import is_prime, root_of_order, triples_for_b1


def coeffs(n, p, z, b1, a2, b2, a3, b3):
    pw = np.array([pow(z, e, p) for e in range(n)], dtype=np.int64)
    ipw = np.array([pow(z, (n - e) % n, p) for e in range(n)], dtype=np.int64)
    def P(x):
        return pw[x] if not isinstance(x, int) else int(pw[x])
    A1, B1 = 1, int(pw[b1])
    A2, B2, A3, B3 = pw[a2], pw[b2], pw[a3], pw[b3]
    L = (A1 - B2) % p * ((A2 - B3) % p) % p * ((A3 - B1) % p) % p
    R = (A1 - B3) % p * ((A2 - B1) % p) % p * ((A3 - B2) % p) % p
    # inverse products (exponents)
    lam = [ipw[(0 + b2) % n], ipw[(a2 + b3) % n], ipw[(a3 + b1) % n]]
    rho = [ipw[(0 + b3) % n], ipw[(a2 + b1) % n], ipw[(a3 + b2) % n]]
    def esym(w):
        e1 = (w[0] + w[1] + w[2]) % p
        e2 = (w[0] * w[1] % p + w[0] * w[2] % p + w[1] * w[2] % p) % p
        e3 = w[0] * w[1] % p * w[2] % p
        return e1, e2, e3
    l1, l2, l3 = esym(lam)
    r1, r2, r3 = esym(rho)
    D0 = (L - R) % p
    D1 = (R * r1 - L * l1) % p
    D2 = (L * l2 - R * r2) % p
    D3 = (R * r3 - L * l3) % p
    return D0, D1, D2, D3


def irreducible_cubic(p, rnd, want_norm_in_group, n):
    while True:
        c2, c1, c0 = rnd.randrange(p), rnd.randrange(p), rnd.randrange(1, p)
        if any((t * t * t + c2 * t * t + c1 * t + c0) % p == 0 for t in range(min(p, 400))):
            continue
        if p > 400:
            # full root test via x^p = x gcd is overkill here; brute force only for p <= 400
            continue
        norm = (-c0) % p
        if (pow(norm, n, p) == 1) == want_norm_in_group:
            return c2, c1, c0


def run(n):
    rnd = random.Random(1818 + n)
    antipodal = (n // 2 - 1) * (n // 2 - 2) // 2          # triples of diameters, one through 1
    print('n=%d   (family D with a pair through 1: %d triples)' % (n, antipodal))
    plist = []
    p = n + 1
    while len(plist) < 3:
        if is_prime(p) and p > 4 * n:
            plist.append(p)
        p += n
    for target in (10 ** 6, 10 ** 9, 2 ** 31 - 10 ** 6):
        p = target - target % n + 1
        while not is_prime(p):
            p += n
        plist.append(p)
    for p in plist:
        z = root_of_order(n, p)
        thetas = [rnd.randrange(2, p) for _ in range(6)]
        thetas = [t for t in thetas if pow(t, n, p) != 1][:4]
        cubics = []
        if p <= 400:
            cubics = [('N(theta) in mu_n', irreducible_cubic(p, rnd, True, n)),
                      ('N(theta) not in mu_n', irreducible_cubic(p, rnd, False, n))]
        tot = ident = sing0 = 0
        stay = [0] * len(thetas)
        singth = [0] * len(thetas)
        cub = [0] * len(cubics)
        cubnz = [0] * len(cubics)
        for b1 in range(1, n):
            a2, b2, a3, b3 = triples_for_b1(n, b1)
            tot += len(a2)
            D0, D1, D2, D3 = coeffs(n, p, z, b1, a2, b2, a3, b3)
            z0 = D0 == 0
            idm = z0 & (D1 == 0) & (D2 == 0) & (D3 == 0)
            # identically zero triples must be exactly the antipodal ones
            anti = (b1 == n // 2) & ((b2 - a2) % n == n // 2) & ((b3 - a3) % n == n // 2)
            if p > 10 ** 5:
                assert (idm == anti).all()
            ident += int(idm.sum())
            sing0 += int(z0.sum())
            for i, th in enumerate(thetas):
                v = (D0 + th * (D1 + th * (D2 + th * D3 % p) % p) % p) % p
                singth[i] += int((v == 0).sum())
                stay[i] += int(((v == 0) & z0).sum())
            for i, (_, (c2, c1, c0)) in enumerate(cubics):
                m = ((D2 - D3 * c2) % p == 0) & ((D1 - D3 * c1) % p == 0) & ((D0 - D3 * c0) % p == 0)
                cub[i] += int(m.sum())
                cubnz[i] += int((m & (D3 != 0)).sum())
        print('  p=%d: triples %d ; Delta identically 0: %d ; singular on mu_n (theta=0): %d' % (p, tot, ident, sing0))
        for i, th in enumerate(thetas):
            print('      theta=%d in F_p: singular on L_theta: %d (of which singular on mu_n too: %d)'
                  % (th, singth[i], stay[i]))
        for i, (name, c) in enumerate(cubics):
            print('      theta of degree 3, %s: singular on L_theta: %d (Delta = nonzero multiple of minpoly: %d)'
                  % (name, cub[i], cubnz[i]))


if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        run(n)
