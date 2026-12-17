#!/usr/bin/env python3
"""S16 lane 11 probe: exact check of the cross-level (quadratic) tower recursion.

Companion to ArkLib/Research/ProximityGap/Frontier/_S16L11TowerQuadraticRecursion.lean.

Everything is checked in the group ring Z[F_p] (exact integers, no floating point): the
additive character is the universal one, psi(a) = basis vector e_a, and products are
convolutions.  An identity that holds here holds for every additive character into every
commutative ring.

For H = mu_m (m a power of two, 2m | p-1) and zeta a generator of mu_{2m}:

  S_b   = sum_{w in H} e_{b w}                       child period
  P_b   = S_b + S_{b zeta}                           parent period (= period of mu_{2m})
  D_b   = S_b - S_{b zeta}                           quadratic-twisted parent period

  [PROD]  S_b * S_c = sum_{u in H} S_{b + c u}
  [X]     sum_{u in H} P_{b (1 + zeta u)} = 2 S_b S_{b zeta}
  [DISC]  D_b^2 = P_b^2 - 2 sum_{u in H} P_{b (1 + zeta u)}
  [QUAD]  2 S_b^2 - 2 P_b S_b + sum_{u in H} P_{b (1 + zeta u)} = 0  (same for S_{b zeta})
  [MSQ]   S_b S_{-b} + S_{b zeta} S_{-b zeta} = sum_{u in H} P_{b (1 - u)}

Usage: python3 s16_l11_tower_recursion.py
"""
import random
import sys


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def generator(p):
    fac = []
    n = p - 1
    q = 2
    while q * q <= n:
        if n % q == 0:
            fac.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        fac.append(n)
    g = 2
    while True:
        if all(pow(g, (p - 1) // f, p) != 1 for f in fac):
            return g
        g += 1


def add(x, y, cy=1):
    z = dict(x)
    for k, v in y.items():
        z[k] = z.get(k, 0) + cy * v
        if z[k] == 0:
            del z[k]
    return z


def scal(c, x):
    return {k: c * v for k, v in x.items() if c * v != 0}


def conv(x, y, p):
    z = {}
    for k1, v1 in x.items():
        for k2, v2 in y.items():
            k = (k1 + k2) % p
            z[k] = z.get(k, 0) + v1 * v2
    return {k: v for k, v in z.items() if v != 0}


def check_instance(p, m, rng, nb=6):
    g = generator(p)
    zeta = pow(g, (p - 1) // (2 * m), p)
    h = zeta * zeta % p
    H = [pow(h, i, p) for i in range(m)]
    assert len(set(H)) == m and zeta not in set(H)

    def S(b):
        z = {}
        for w in H:
            k = b * w % p
            z[k] = z.get(k, 0) + 1
        return z

    def P(b):
        return add(S(b), S(b * zeta % p))

    res = {"PROD": True, "X": True, "DISC": True, "QUAD": True, "MSQ": True}
    bs = [0, 1] + [rng.randrange(1, p) for _ in range(nb)]
    for b in bs:
        c = rng.randrange(0, p)
        # [PROD]
        lhs = conv(S(b), S(c), p)
        rhs = {}
        for u in H:
            rhs = add(rhs, S((b + c * u) % p))
        res["PROD"] &= lhs == rhs
        # [X]
        A, B = S(b), S(b * zeta % p)
        AB = conv(A, B, p)
        Q = {}
        for u in H:
            Q = add(Q, P(b * (1 + zeta * u) % p))
        res["X"] &= Q == scal(2, AB)
        # [DISC]
        Pb = add(A, B)
        Db = add(A, B, -1)
        res["DISC"] &= conv(Db, Db, p) == add(conv(Pb, Pb, p), Q, -2)
        # [QUAD]
        for X in (A, B):
            t = add(scal(2, conv(X, X, p)), scal(2, conv(Pb, X, p)), -1)
            t = add(t, Q)
            res["QUAD"] &= t == {}
        # [MSQ]
        lhs = add(conv(A, S(-b % p), p), conv(B, S(-b * zeta % p), p))
        rhs = {}
        for u in H:
            rhs = add(rhs, P(b * (1 - u) % p))
        res["MSQ"] &= lhs == rhs
    return res


def main():
    rng = random.Random(20261216)
    inst = []
    for m in (1, 2, 4, 8, 16, 32, 64):
        found = 0
        p = 2 * m + 1
        while found < 3:
            if p % (2 * m) == 1 and is_prime(p):
                inst.append((p, m))
                found += 1
                # jump so that the three primes sit at different scales
                p = p * 7 + 2 * m - (p * 7) % (2 * m) + 1 - 2 * m
            p += 2 * m
    allok = True
    print("p m PROD X DISC QUAD MSQ")
    for p, m in inst:
        r = check_instance(p, m, rng)
        allok &= all(r.values())
        print(p, m, *[int(r[k]) for k in ("PROD", "X", "DISC", "QUAD", "MSQ")])
    print("ALL IDENTITIES EXACT:", allok)
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
