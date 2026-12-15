#!/usr/bin/env python3
"""Independent verifier for QuarterNonToricConjugatePhase.lean.  Parts 1 and 3 are floating-point
checks (tolerance 1e-9 or tighter); part 2 is an exact integer enumeration.
1. Numerically checks the unsquared conjugate-reciprocal identity on S^1 for four random
   configurations.  (The Blaschke-pair statements are not tested here; the cross-head one is the
   Lean theorem `non_toric_no_cross_head_blaschke`.)
2. Enumerates the natural-number tuples allowed by `mu64_non_toric_partial_classification`:
   exactly 7 profiles (m, rA, rB, rC), always dP + dQ + |K| <= 4 < 12 <= rC, and the K = 0
   classification.
3. On two concrete N = 16, m = 4 non-toric (4,3,3) pencils over C, checks that both missing
   roots alpha and gamma have absolute value 1 and are not 16th roots of unity (so the
   |alpha| = 1 condition is sharp), and that the combinatorial valuations
   v_pi(L_A(z)) - v_pi(L_B(z)) at the three points of C fit the shape
   const + min(2^{v_2(z - z0)}, M) for some (z0, M).  The last is a three-point consistency
   check of the nearest-point profile, not a verification of it.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import cmath
import numpy as np


def check_unsquared_identity():
    rng = np.random.default_rng(2026)
    for dP, dQ, nA, nB in [(0, 1, 14, 13), (1, 1, 14, 14), (0, 2, 15, 13), (2, 1, 12, 11)]:
        A = np.exp(1j * rng.uniform(0, 2 * np.pi, nA))
        B = np.exp(1j * rng.uniform(0, 2 * np.pi, nB))
        rP = rng.uniform(-2, 2, dP) + 1j * rng.uniform(-2, 2, dP)
        rQ = rng.uniform(-2, 2, dQ) + 1j * rng.uniform(-2, 2, dQ)
        z = np.exp(1j * rng.uniform(0, 2 * np.pi))

        def eval_M(roots, w):
            v = 1 + 0j
            for r in roots:
                v *= (w - r)
            return v

        def eval_Mstar(roots, w):
            v = 1 + 0j
            for r in roots:
                v *= (1 - np.conj(r) * w)
            return v

        pA, pB = np.prod(A), np.prod(B)
        LA, LB = eval_M(A, z), eval_M(B, z)
        assert abs(LA - ((-1) ** nA) * pA * (z ** nA) * np.conj(LA)) < 1e-10
        assert abs(eval_Mstar(rP, z) - (z ** dP) * np.conj(eval_M(rP, z))) < 1e-10
        val = (eval_M(rP, z) * LA) / (eval_M(rQ, z) * LB)
        lhs = val / np.conj(val)
        rhs = (
            ((-1) ** (nA - nB))
            * (pA / pB)
            * (z ** (nA + dP - nB - dQ))
            * (eval_M(rP, z) * eval_Mstar(rQ, z))
            / (eval_M(rQ, z) * eval_Mstar(rP, z))
        )
        assert abs(lhs - rhs) < 1e-10
    print("PASS 1: Exact unsquared conjugate-reciprocal S^1 identity verified to < 1e-10")


def check_mu64_non_toric_classification():
    checked = 0
    profiles = set()
    for m in range(1, 16):
        for rA in range(m + 1):
            for rB in range(rA + 1):
                if rB == m:
                    continue
                for rC in range(rB + 1):
                    if 2 * (rA + rB + rC) - 3 * m <= 36:
                        continue
                    for a0 in range(m - rA + 1):
                        for b0 in range(m - rB + 1):
                            if a0 != 0 and b0 != 0:
                                continue
                            for dP in range(m - rA - a0 + 1):
                                for dQ in range(m - rB - b0 + 1):
                                    K = 2 * (a0 - b0) + (rA + dP) - (rB + dQ)
                                    assert dP + dQ + abs(K) < rC
                                    assert dP + dQ + abs(K) <= 4 < 12 <= rC
                                    profiles.add((m, rA, rB, rC))
                                    checked += 1
                                    if K == 0:
                                        cond1 = (rA == rB + 1 and a0 == 0 and b0 == 0 and dP == 0 and dQ == 1)
                                        cond2 = (
                                            m == 15 and rA == 15 and rB == 13 and a0 == 0 and dP == 0
                                            and ((b0 == 1 and dQ == 0) or (b0 == 0 and dQ == 2))
                                        )
                                        cond3 = (
                                            m == 15 and rA == 14 and rB == 14 and a0 == 0 and b0 == 0
                                            and ((dP == 0 and dQ == 0) or (dP == 1 and dQ == 1))
                                        )
                                        assert cond1 or cond2 or cond3
    assert len(profiles) == 7, sorted(profiles)
    print(f"PASS 2: All {checked} <=1-full-head mu_64 non-toric tuples ({len(profiles)} profiles) satisfy dP+dQ+|K| < rC & exact K=0 classification")


def check_mu16_sharpness_and_vpi():
    N = 16
    mu = [cmath.exp(2j * cmath.pi * k / N) for k in range(N)]

    def poly_from_roots(roots):
        p = np.array([1.0 + 0j])
        for r in roots:
            p = np.convolve(p, [1.0, -r])
        return p

    def v2(x):
        x %= N
        if x == 0:
            return 4
        c = 0
        while (x & 1) == 0:
            x >>= 1
            c += 1
        return c

    def vpi_poly(S, z):
        return sum(1 << v2(z - a) for a in S)

    for A, B, C in [((0, 1, 2, 3), (4, 6, 12), (5, 10, 11)), ((0, 1, 2, 3), (4, 7, 10), (5, 13, 14))]:
        LA = poly_from_roots([mu[i] for i in A])
        LB = poly_from_roots([mu[i] for i in B])
        z1, z2, z3 = mu[C[0]], mu[C[1]], mu[C[2]]
        f1 = np.polyval(LA, z1) / np.polyval(LB, z1)
        f2 = np.polyval(LA, z2) / np.polyval(LB, z2)
        f3 = np.polyval(LA, z3) / np.polyval(LB, z3)
        lam = (f2 - f1) / (z2 - z1)
        alpha = z1 - f1 / lam
        assert abs(f3 - lam * (z3 - alpha)) < 1e-10
        assert abs(abs(alpha) - 1.0) < 1e-10
        # alpha is a genuine (non-toric) missing root: it is not a 16th root of unity
        assert min(abs(alpha - w) for w in mu) > 1e-3
        # Third head: L_A - lam * (X - alpha) * L_B = c * (X - gamma) * L_C with |gamma| = 1,
        # gamma not a 16th root of unity
        LC = poly_from_roots([mu[i] for i in C])
        third = LA - lam * np.convolve(LB, [1.0, -alpha])
        quot, rem = np.polydiv(third, LC)
        assert len(quot) == 2 and abs(quot[0]) > 1e-9 and max(abs(rem)) < 1e-9
        gamma = -quot[1] / quot[0]
        assert abs(abs(gamma) - 1.0) < 1e-9
        assert min(abs(gamma - w) for w in mu) > 1e-3
        # Three-point consistency check of the nearest-point shape
        # v_pi(L_A/L_B) = const + min(2^{v_2(z-z0)}, M)
        diffs = [(z, vpi_poly(A, z) - vpi_poly(B, z)) for z in C]
        found = False
        for z0 in range(N):
            for M in range(1, 20):
                vals = [d - min(1 << v2(z - z0), M) for z, d in diffs]
                if len(set(vals)) == 1:
                    found = True
                    break
            if found:
                break
        assert found
    print("PASS 3: Verified N=16 non-toric (4,3,3) sharpness (|alpha|=|gamma|=1, both off mu_16) & 3-point v_pi nearest-point consistency")


if __name__ == "__main__":
    check_unsquared_identity()
    check_mu64_non_toric_classification()
    check_mu16_sharpness_and_vpi()
