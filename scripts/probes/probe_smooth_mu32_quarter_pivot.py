#!/usr/bin/env python3
"""Independent verification probe for Milestone 6A:
SmoothMu32QuarterPivotFailure.lean.

Verifies the universal char-0 D=3 3-split on mu_16 lifted via X -> X^2 to the
literal smooth dyadic subgroup H = mu_32 (n = 32, k = 8, d = 7, e = 17, t = 15):
  P0(Y) = (Y - 1)(Y - w)(Y + 1)             [roots w^{0, 1, 8}]
  P1(Y) = (Y - w^2)(Y - w^9)(Y - w^10)      [roots w^{2, 9, 10}]
  P0(Y) - w^2 P1(Y) = (1 - w^2)(Y - w^3)(Y - w^5)(Y - w^7) [roots w^{3, 5, 7}]

Checks:
1. The pencil identity at all 32 points of H in each field below (16 distinct
   values of Y = X^2, more than its Y-degree 3, so it holds as a polynomial
   identity over that field).  The characteristic-free identity over
   Z[w]/(w^8 + 1) is the private Lean lemma `split_identity`; this probe does not
   re-derive it symbolically.
2. Literal smooth subgroup H = mu_32 < ZMod 10177 (10177 = 1 + 32*318, budget
   floor(10177/159) = 64 = 2n < 66): the four 14-site cores, all 66 keys
   distinct, and an explicit separating (a, b) for which each of the 66
   distinct scalars gamma puts the line point U + gamma*W within t = 15
   agreements of a degree<=7 head, with a nonzero fresh-site mismatch
   (den != 0) for every event.  The probe does NOT separately search for
   joint agreement of the received pair on 15 sites; in the Lean module that
   half of the MCA event follows from the fresh-site mismatch together with
   k = 8 <= 14 = |core| (two degree<=7 polynomials agreeing on a core are
   equal).
3. Literal smooth subgroup H = mu_32 inside BOTH designated production prime
   fields P1 (PrizeShapePrimeP30.P) and P2 (PrizeShapePrimeP30Second.P): a
   primitive 32nd root of unity (for P1 taken from a quadratic non-residue,
   for P2 from g^(2^25)), the cores, and all 66 keys distinct.  Note that
   66/P is about 2^-152, far below the prize tolerance 2^-128, so this is a
   count statement only.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import math


def verify_mu32_field(name, p, zeta, check_sep=False):
    assert pow(zeta, 32, p) == 1 and pow(zeta, 16, p) == p - 1
    w = pow(zeta, 2, p)
    assert pow(w, 8, p) == p - 1
    assert pow(w, 16, p) == 1

    H = [pow(zeta, i, p) for i in range(32)]
    assert len(set(H)) == 32

    def g12(x):
        y = (x * x) % p
        return ((y - 1) * (y - w) * (y + 1)) % p

    def g13(x):
        y = (x * x) % p
        return (pow(w, 2, p) * (y - pow(w, 2, p)) * (y - pow(w, 9, p)) * (y - pow(w, 10, p))) % p

    # Verify exact identity g12(x) - g13(x) == (1 - w^2) * prod_{r in {3,5,7}} (x^2 - w^r)
    for x in H:
        y = (x * x) % p
        lhs = (g12(x) - g13(x)) % p
        rhs = (
            (1 - pow(w, 2, p))
            * (y - pow(w, 3, p))
            * (y - pow(w, 5, p))
            * (y - pow(w, 7, p))
        ) % p
        assert lhs == rhs

    def bucket(i):
        r = i % 16
        if r in (0, 1, 8):
            return 0  # B12
        elif r in (2, 9, 10):
            return 1  # B13
        elif r in (3, 5, 7):
            return 2  # B23
        elif r == 4:
            return 3  # E1
        elif r == 6:
            return 4  # E2
        elif r == 11:
            return 5  # E3
        else:
            return 6  # Brem (12, 13, 14, 15)

    counts = [sum(1 for i in range(32) if bucket(i) == b) for b in range(7)]
    assert counts == [6, 6, 6, 2, 2, 2, 8], f"Bad counts: {counts}"

    # Find c avoiding {0, 1} U {g13(x)/g12(x) : bucket(i) in {3,4,5,6}}
    bad_c = {0, 1}
    for i in range(32):
        if bucket(i) >= 3:
            assert g12(H[i]) != 0
            bad_c.add((g13(H[i]) * pow(g12(H[i]), -1, p)) % p)
    c = next(cand for cand in range(2, p) if cand not in bad_c)

    def head_eval(h, x):
        if h == 0:
            return (0, 0, 0)
        elif h == 1:
            v = g12(x)
            return (0, (x * v) % p, v)
        elif h == 2:
            v = g13(x)
            return (0, (x * v) % p, v)
        else:
            v = g12(x)
            return (v, (c * x * v) % p, (c * v) % p)

    owner_map = [0, 0, 1, 0, 1, 2, 3]
    rec = [head_eval(owner_map[bucket(i)], H[i]) for i in range(32)]

    core_buckets = {
        0: {0, 1, 3},
        1: {0, 2, 4},
        2: {1, 2, 5},
        3: {0, 6},
    }
    for h in range(4):
        core_h = [i for i in range(32) if bucket(i) in core_buckets[h]]
        assert len(core_h) == 14
        for i in core_h:
            assert head_eval(h, H[i]) == rec[i]

    fresh_map = {
        0: [2],
        1: [1, 3],
        2: [0, 3],
        3: [1, 3],
        4: [0, 3],
        5: [0, 3],
        6: [0, 1, 2],
    }
    keys = []
    events = []
    for i in range(32):
        x = H[i]
        ux, vx, wx = rec[i]
        for h in fresh_map[bucket(i)]:
            ph, qh, rh = head_eval(h, x)
            den = (rh - wx) % p
            assert den != 0
            k0 = ((ux - ph) * pow(den, -1, p)) % p
            k1 = ((vx - qh) * pow(den, -1, p)) % p
            assert k1 == (-x) % p
            keys.append((k0, k1))
            events.append((h, i))

    assert len(events) == 66 == 2 * 32 + 2
    assert len(set(keys)) == 66
    assert math.comb(66, 2) == 2145 <= p

    if check_sep:
        sep_b = next(b for b in range(p) if len({(k0 + b * k1) % p for k0, k1 in keys}) == 66)
        a, b = 1, sep_b
        U_word = [(a * rec[i][0] + b * rec[i][1]) % p for i in range(32)]
        W_word = [rec[i][2] for i in range(32)]
        bad_scalars = set()
        for (h, i_fresh), (k0, k1) in zip(events, keys):
            gamma = (a * k0 + b * k1) % p
            agree = 0
            for j in range(32):
                ph, qh, rh = head_eval(h, H[j])
                if (a * ph + b * qh + gamma * rh) % p == (U_word[j] + gamma * W_word[j]) % p:
                    agree += 1
            assert agree >= 15
            bad_scalars.add(gamma)
        assert len(bad_scalars) == 66
        # Verify finite Johnson radius: (32 - 17)^2 = 225 > 224 = 32 * 7
        assert (32 - 17) ** 2 == 225 > 224 == 32 * 7
        assert p // 159 == 64 < 66
        print(
            f"  [PASS+SEP] {name} (p={p}): c={c}, sep=(1,{sep_b}), "
            f"|B|>=66 > 64=2n, 17/32 < 1 - sqrt(7/32)"
        )
    else:
        print(
            f"  [PASS] {name} (p={p}): c={c}, 66 distinct keys (= 2n + 2), "
            f"17/32 < 1 - sqrt(7/32)"
        )


def main():
    print("=== Milestone 6A Probe: Universal Smooth H = mu_32 Quarter-Pivot Failure ===")
    # 1. ZMod 10177 (10177 = 1 + 32 * 318; primitive root 7)
    p0 = 10177
    assert pow(7, (p0 - 1) // 2, p0) != 1 and pow(7, (p0 - 1) // 3, p0) != 1
    assert pow(7, (p0 - 1) // 53, p0) != 1
    zeta0 = pow(7, (p0 - 1) // 32, p0)
    verify_mu32_field("ZMod 10177", p0, zeta0, check_sep=True)

    # 2. First designated production prime P1 (PrizeShapePrimeP30.P)
    P1 = 365375409332725729550921208179070755120141565953
    # From _PrizeShapePrimeP30.lean: g of order 2^30 -> zeta = g^(2^25)
    # Find generator via primitive root or use exact g from repo if known; here 5^( (P1-1)/32 )
    g1_prim = next(x for x in range(2, 100) if pow(x, (P1 - 1) // 2, P1) != 1)
    zeta1 = pow(g1_prim, (P1 - 1) // 32, P1)
    verify_mu32_field("First Designated Prime P1", P1, zeta1)

    # 3. Second designated production prime P2 (PrizeShapePrimeP30Second.P)
    P2 = 730750818665451459101842416358141509841924915201
    g2 = 192152681249815148642741928588691886362054863855
    zeta2 = pow(g2, 2**25, P2)
    verify_mu32_field("Second Designated Prime P2", P2, zeta2)

    print("=== ALL CHECKS PASSED ===")


if __name__ == "__main__":
    main()
