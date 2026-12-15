#!/usr/bin/env python3
"""Independent exact verifier for QuarterFourHeadWronskianPullbacks.lean:
1. Checks the 4-canonical-subpencil pairwise-coprimality and site-count identities
   across all 4^4 = 256 value patterns and random polynomials over F_101.
2. Recomputes the constant-CR and general-4-head subdegree, rank, divisor,
   orbifold-excess, and piecewise non-dihedral inner-degree floors in exact rational arithmetic.
   The genus floors are checked only in the Lean module, not here.

Like the Lean module, part 2 is arithmetic on the numbers that the written Wronskian /
adjunction argument produces; it does not construct or test any pencil, cover or MCA event.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math
import random
from fractions import Fraction
from itertools import product

N = 2**30
D = 268435454


def check_pointwise_subpencil_identity():
    for v in product(range(4), repeat=4):
        p4 = sum(1 for i in range(4) for j in range(i + 1, 4) if v[i] == v[j])
        w_cnt = 0
        t_cnt = 0
        for i in range(4):
            rem = [v[j] for j in range(4) if j != i]
            s_i = sum(1 for a in range(3) for b in range(a + 1, 3) if rem[a] == rem[b])
            if s_i == 1:
                w_cnt += 1
            if s_i == 3 and p4 == 3:
                t_cnt += 1
        assert w_cnt == 2 * (p4 == 1) + 4 * (p4 == 2) + 3 * (p4 == 3)
        assert t_cnt == (p4 == 3)
    print("PASS 1: Exact 4-canonical-subpencil pointwise site identity verified on all 256 Fin 4 -> Fin 4 patterns")


def check_finite_field_subpencil_factorization():
    p = 101
    rng = random.Random(2026)

    def poly_trim(a):
        a = [x % p for x in a]
        while a and a[-1] == 0:
            a.pop()
        return a

    def poly_sub(a, b):
        m = max(len(a), len(b))
        return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)])

    def poly_mul(a, b):
        if not a or not b:
            return []
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
        return poly_trim(out)

    def poly_divmod(a, b):
        a = poly_trim(a)
        b = poly_trim(b)
        assert b
        q = [0] * max(0, len(a) - len(b) + 1)
        inv_lc = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            coef = (a[-1] * inv_lc) % p
            q[shift] = coef
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - coef * b[i]) % p
            a = poly_trim(a)
        return poly_trim(q), a

    def poly_gcd(a, b):
        a, b = poly_trim(a), poly_trim(b)
        while b:
            _, r = poly_divmod(a, b)
            a, b = b, r
        if a:
            inv_lc = pow(a[-1], -1, p)
            a = [(x * inv_lc) % p for x in a]
        return a

    def poly_eval(a, x):
        acc = 0
        for c in reversed(a):
            acc = (acc * x + c) % p
        return acc

    def lin(r):
        return [(-r) % p, 1]

    trials = 0
    for _ in range(40):
        roots = rng.sample(range(p), 12)
        H = poly_mul(lin(roots[0]), lin(roots[1]))
        g3 = lin(roots[2])
        g2 = lin(roots[3])
        g1 = lin(roots[4])
        # Build P1 = g3*g2*A, Q1 = g3*g1*B, R1 = g2*g1*C with random factors
        A = [rng.randrange(1, p), rng.randrange(1, p)]
        B = [rng.randrange(1, p), rng.randrange(1, p)]
        C = [rng.randrange(1, p), rng.randrange(1, p)]
        P = poly_mul(H, poly_mul(g3, poly_mul(g2, A)))
        Q = poly_mul(H, poly_mul(g3, poly_mul(g1, B)))
        R = poly_mul(H, poly_mul(g2, poly_mul(g1, C)))
        if P == Q or P == R or Q == R:
            continue
        H_g = poly_gcd(P, poly_gcd(Q, R))
        P1, r1 = poly_divmod(P, H_g)
        Q1, r2 = poly_divmod(Q, H_g)
        R1, r3 = poly_divmod(R, H_g)
        assert not r1 and not r2 and not r3
        gs = [
            poly_gcd(poly_sub(Q1, P1), poly_sub(R1, P1)),
            poly_gcd(Q1, R1),
            poly_gcd(P1, R1),
            poly_gcd(P1, Q1),
        ]
        for i in range(4):
            for j in range(i + 1, 4):
                assert poly_gcd(gs[i], gs[j]) == [1]
        # Verify global site-count sum on all x in F_101
        n211 = n22 = n31 = 0
        W = [0, 0, 0, 0]
        T31 = [0, 0, 0, 0]
        for x in range(p):
            v = (0, poly_eval(P, x), poly_eval(Q, x), poly_eval(R, x))
            p4 = sum(1 for i in range(4) for j in range(i + 1, 4) if v[i] == v[j])
            n211 += (p4 == 1)
            n22 += (p4 == 2)
            n31 += (p4 == 3)
            for i in range(4):
                rem = [v[j] for j in range(4) if j != i]
                s_i = sum(1 for a in range(3) for b in range(a + 1, 3) if rem[a] == rem[b])
                W[i] += (s_i == 1)
                T31[i] += (s_i == 3 and p4 == 3)
        assert sum(W) == 2 * n211 + 4 * n22 + 3 * n31
        assert sum(T31) == n31
        trials += 1
    assert trials == 40
    print(f"PASS 2: Verified 4-canonical-subpencil pairwise coprimality & global site-count identity on {trials} F_101 trials")


def check_exact_wronskian_bounds():
    # 1. Constant-CR 4-fiber at 469,762,049: (4,3), M=19
    Z469 = 536870904
    lam4 = (Fraction(Z469) - Fraction(7, 19) * N) / 9
    assert math.ceil(lam4 / 2) == 7848990
    assert 134217727 // 7848990 == 17
    for m0, expected in [
        (134217727, [19173961, 134217727]),
        (134217726, [22369621, 44739242, 67108863, 134217726]),
    ]:
        surv = [m0 // s for s in range(1, 18) if m0 % s == 0 and m0 // s - 1 >= 7848990]
        assert sorted(surv) == expected
    # Check E_full > 0.124223 across all 8 stages
    for m0 in (134217727, 134217726):
        for s in range(1, 18):
            if m0 % s != 0:
                continue
            t = m0 // s
            if t - 1 < 7848990:
                continue
            for h in (1, 2):
                if t % h != 0:
                    continue
                E_lb = 2 * (lam4 - 4 * h) / (2 * (t + h) - lam4)
                assert E_lb / s > Fraction(124223, 1000000)
                if s in (6, 7):
                    assert E_lb > 1
    # 2. General 4-head at 469,762,049: (6,5), M=41
    Zgen = 402653177
    lamg = (Fraction(Zgen) - Fraction(11, 41) * N) / 20
    assert math.ceil(lamg / 2) == 2864403
    for h in (1, 2):
        E_lb = 2 * (lamg - 4 * h) / (2 * (D + h) - lamg)
        assert E_lb > Fraction(21571, 1000000)
    # 3. Uniform non-dihedral schedules
    # 3a. Const-CR >= 4,135,562
    for h, k, r_lo, r_hi in [(5, 5, 0, 16), (5, 4, 17, 19), (5, 3, 20, 20), (4, 3, 21, 21)]:
        M = h * k + h + k
        assert 4 * (2**r_hi) * (k**4) < N
        slope = Fraction(447392433) - Fraction(h + k, M) * N
        for r in range(r_lo, r_hi + 1):
            w_min = max(2, 1 + math.ceil(slope / ((M - 1) * (2**r))))
            assert (2**r) * w_min >= 4135562
    assert (2**22) * 2 >= 4135562
    # 3b. General 4-head 469M >= 2,097,152
    S469 = 402653179
    z2_469 = Fraction(S469, 2) + Fraction(S469 * S469, 6 * D)
    for h, k, r_lo, r_hi in [(6, 6, 0, 17), (6, 5, 18, 18), (12, 4, 19, 19)]:
        M = h * k + h + k
        assert 4 * (2**r_hi) * (k**4) < N
        alpha = Fraction(h + k, M)
        assert z2_469 > alpha * N + (M - 1) * (2**r_hi)
        slope = Fraction(933, 1000) * S469 - alpha * N
        for r in range(r_lo, r_hi + 1):
            w_min = max(3, 1 + math.ceil(slope / ((M - 1) * (2**r))))
            assert (2**r) * w_min >= 2097152
    # 3c. General 4-head 480M >= 524,288
    S480 = 335544325
    z2_480 = Fraction(S480, 2) + Fraction(S480 * S480, 6 * D)
    for h, k, r_lo, r_hi in [(8, 7, 0, 16), (10, 6, 17, 17)]:
        M = h * k + h + k
        assert 4 * (2**r_hi) * (k**4) < N
        alpha = Fraction(h + k, M)
        assert z2_480 > alpha * N + (M - 1) * (2**r_hi)
        slope = Fraction(933, 1000) * S480 - alpha * N
        for r in range(r_lo, r_hi + 1):
            w_min = max(3, 1 + math.ceil(slope / ((M - 1) * (2**r))))
            assert (2**r) * w_min >= 524288
    print("PASS 3: All exact rational Wronskian subdegree, divisor, excess, and uniform non-dihedral floors verified")


if __name__ == "__main__":
    check_pointwise_subpencil_identity()
    check_finite_field_subpencil_factorization()
    check_exact_wronskian_bounds()
