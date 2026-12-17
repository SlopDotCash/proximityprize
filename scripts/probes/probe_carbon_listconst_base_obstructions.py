#!/usr/bin/env python3
"""Verification probe for CarbonListConstBaseObstructions.

Checks:
1. Exact vs. 9-point windowed DP counts for uniform leaf signatures flat(6, 4) at s=65
   (rate 1/4, h=256), flat(6, 2) at s=33 (rate 1/8, h=256), and flat(7, 2) at s=33
   (rate 1/16, h=512).
2. Exact 128-bit field cutoffs `reciprocalFieldLimit`, quadratic-extension base cutoffs
   `reciprocalQuadSubfieldLimit`, dominance over `SmoothBaseSubfieldObstruction.fieldLimit`,
   and containment of both designated prize primes P1 and P2.
3. End-to-end finite-field verification on a small smooth coset (d=2, h=16 over F_17),
   confirming even exponent sums, constant L(1)^2 per bucket, and distinctness + exact
   agreement count of the interpolated two-anchor codewords.
"""

from __future__ import annotations

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
from collections import defaultdict


P1 = 365375409332725729550921208179070755120141565953
P2 = 730750818665451459101842416358141509841924915201

OLD_FIELD_LIMIT = [
    14710087252655939189338400178512396969702309494783,
    2025842497317941427856674411260371347037,
    309383378205371379825515213835666128450703903,
]


def exact_flat_dp(depth: int, vmax: int) -> list[dict[int, int]]:
    """Exact polynomial convolution for uniform leaf signatures flat(depth, v)."""
    rows: list[dict[int, int]] = [{0: 1}, {1: 2}, {2: 1}] + [{} for _ in range(vmax - 2)]
    for _ in range(depth):
        nxt: list[dict[int, int]] = [defaultdict(int) for _ in range(vmax + 1)]
        for v in range(vmax + 1):
            for occ, mult in ((0, 1), (1, 2), (2, 1)):
                if occ <= v:
                    sub = rows[v - occ]
                    for s1, c1 in sub.items():
                        for s2, c2 in sub.items():
                            nxt[v][occ + s1 + s2] += mult * c1 * c2
        rows = [dict(d) for d in nxt]
    return rows


def wbase(r_div: int, d: int) -> int:
    return max(0, (1 << d) // r_div - 4)


def windowed_flat_dp(r_div: int, depth: int) -> list[list[int]]:
    """Exact replica of Lean's 9-point Win5Grid recursion."""
    grid = [[0] * 9 for _ in range(5)]
    grid[0][0] = 1
    grid[1][1] = 2
    grid[2][2] = 1
    for d in range(depth):
        nxt = [[0] * 9 for _ in range(5)]
        bp = wbase(r_div, d)
        bn = wbase(r_div, d + 1)
        for v in range(5):
            for idx in range(9):
                s = bn + idx
                tot = 0
                for occ, mult in ((0, 1), (1, 2), (2, 1)):
                    if occ <= v:
                        for i1 in range(9):
                            s1 = bp + i1
                            if occ + s1 + bp <= s and s - occ - s1 - bp < 9:
                                i2 = s - occ - s1 - bp
                                tot += mult * grid[v - occ][i1] * grid[v - occ][i2]
                nxt[v][idx] = tot
        grid = nxt
    return grid


def verify_small_field_witness() -> None:
    """Exhaustive F_17 check at d=2 (M=16, b=4, s=5, v=2)."""
    p = 17
    z = 3  # primitive 16-th root of unity mod 17 (3^8 = 16 = -1 mod 17)
    assert pow(z, 8, p) == p - 1 and pow(z, 16, p) == 1

    # Enumerate depth-2 halving tree positions in Z_16 \ {0, 8}
    # Root j=4: {4, 12}; Left j=2: {2, 14}, leaves j=1: {1, 15}, j=7: {7, 9};
    # Right j=6: {6, 10}, leaves j=3: {3, 13}, j=5: {5, 11}.
    def enum_masks(d: int, j: int, M: int = 16):
        choices = [
            (0, ()),
            (1, (j,)),
            (1, (M - j,)),
            (2, (j, M - j)),
        ]
        if d == 0:
            return [(occ, list(exps), (occ,)) for occ, exps in choices]
        left = enum_masks(d - 1, j // 2, M)
        right = enum_masks(d - 1, (M - j) // 2, M)
        out = []
        for occ, exps in choices:
            for _, el, sl in left:
                for _, er, sr in right:
                    sig = tuple(occ + x for x in sl) + tuple(occ + x for x in sr)
                    out.append((occ, list(exps) + el + er, sig))
        return out

    all_masks = enum_masks(2, 4, 16)
    assert len(all_masks) == 4**7
    flat_s5 = [exps for _, exps, sig in all_masks if sig == (2, 2, 2, 2) and len(exps) == 5]
    assert len(flat_s5) == 48  # matches g2[2][5] = 48!

    buckets: dict[int, set[int]] = defaultdict(set)
    by_bucket_sign: dict[tuple[int, int], list[tuple[int, ...]]] = defaultdict(list)
    for exps in flat_s5:
        s_exp = sum(exps)
        assert s_exp % 2 == 0
        bkt = (s_exp % 16) // 2
        loc1 = 1
        for e in exps:
            loc1 = (loc1 * (1 - pow(z, e, p))) % p
        buckets[bkt].add((loc1 * loc1) % p)
        by_bucket_sign[(bkt, loc1)].append(tuple(sorted(exps)))

    # Every bucket has a unique L(1)^2 value!
    for bkt, sqs in buckets.items():
        assert len(sqs) == 1, f"bucket {bkt} had multiple squares: {sqs}"

    # Pick largest (bucket, L(1)) fiber and verify distinct degree-<4 RS codewords with >= 6 agreements
    best_key, best_family = max(by_bucket_sign.items(), key=lambda kv: len(kv[1]))
    bkt, v_star = best_key
    assert len(best_family) >= 3  # 48 / 16 = 3

    # Center word: f(z^i) = 0 outside {0}, f(1) = v_star / c where c = (-1)^5 * z^(2*bkt)
    c_val = ((p - 1) * pow(z, 2 * bkt, p)) % p
    c_inv = pow(c_val, p - 2, p)
    codewords = set()
    for S in best_family:
        # P_S(X) = 1 - c_inv * L_S(X), degree <= 4 (since L_S(0) = c_val cancels constant term, / X)
        # More directly: Q_S(X) = (c_val - L_S(X)) * c_inv / X has deg <= 4!
        # Evaluate codeword u_S(z^i) for i=0..15:
        # Recall TwoAnchorListWitness at m=1: center has y(1) = v_star, y(z^i) = 0 for i != 0,
        # and P_S(X) = (L_S(X) - c_val) / X ... wait: deg(L_S) = 5 = b+1, so (L_S(X) - L_S(0)) / X has deg 4?
        # Wait: b=4 means deg < 4 (max deg 3)! No: for b=4 (dimension 4), |S| = b+1 = 5 gives deg((L_S(X)-c)/X) = 4,
        # which has degree <= 4 (dimension 5)! Let's check TwoAnchorListWitness: code dimension is b*m,
        # and S has size b+1! Why does (L_S(X) - c) drop to deg < b? Wait: TwoAnchorListWitness multiplies
        # by (X - a_neg)^(m-1) and divides by X^m? No: TwoAnchorListWitness uses H(X) = X^m - ...!
        # At m=1, P_S(X) = L_S(X) - X^b * ... wait: L_S is MONIC of degree b+1, and X*(X^b - ...) cancels BOTH X^(b+1) AND X^0!
        # YES! L_S(X) = X^(b+1) + ... + c_val, so L_S(X) - X^(b+1) - c_val = X * Q_S(X) with deg(Q_S) <= b - 1 = 3!
        word = []
        for i in range(16):
            xi = pow(z, i, p)
            ls = 1
            for e in S:
                ls = (ls * (xi - pow(z, e, p))) % p
            # Q_S(xi) = (L_S(xi) - xi^5 - c_val) / xi mod p
            qs = ((ls - pow(xi, 5, p) - c_val) * pow(xi, p - 2, p)) % p
            word.append(qs)
        codewords.add(tuple(word))
        # Center y(xi) = (-xi^5 - c_val)/xi for xi != 1, and (v_star - 1 - c_val)/1 at xi = 1
        center = [
            ((v_star - 1 - c_val) % p) if i == 0 else (((-pow(pow(z, i, p), 5, p) - c_val) * pow(pow(z, i, p), p - 2, p)) % p)
            for i in range(16)
        ]
        agreements = sum(1 for a, b in zip(word, center) if a == b)
        assert agreements >= 6  # b + 2 = 6 agreements at m=1!
    assert len(codewords) == len(best_family)


def main() -> None:
    exact6 = exact_flat_dp(6, 4)
    exact7 = exact_flat_dp(7, 2)

    q_grid = windowed_flat_dp(1, 6)
    e_grid = windowed_flat_dp(2, 6)
    s_grid = windowed_flat_dp(4, 7)

    specs = [
        (
            "Rate 1/4 (h=256, d=6)",
            256,
            q_grid[4][5],
            exact6[4][65],
            4833163105090110452283549927772992,
            6424375707480528248335684864073715990288701740698941814155443892649983,
            80152203385063147297785797959897832,
            OLD_FIELD_LIMIT[0],
        ),
        (
            "Rate 1/8 (h=256, d=6)",
            256,
            e_grid[2][5],
            exact6[2][33],
            138580058539748828672,
            184204493468546650955068706480349931717865088840548483071,
            13572195602353609277099175827,
            OLD_FIELD_LIMIT[1],
        ),
        (
            "Rate 1/16 (h=512, d=7)",
            512,
            s_grid[2][5],
            exact7[2][33],
            8547066543055213940224,
            5680500065432795698234552625608348455184734439050693312511,
            75369092242329651785581365973,
            OLD_FIELD_LIMIT[2],
        ),
    ]

    for label, h, w_val, ex_val, exp_w, q_lim, q_sub2, old_lim in specs:
        assert w_val == exp_w <= ex_val
        assert h * (q_lim >> 128) < w_val <= h * ((q_lim + 1) >> 128)
        assert q_sub2 * q_sub2 <= q_lim < (q_sub2 + 1) * (q_sub2 + 1)
        assert q_lim > old_lim * (10**13)
        assert P1 <= q_lim and P2 <= q_lim
        print(
            f"{label}: window={w_val} ({100.0 * w_val / ex_val:.2f}% of exact {ex_val}), "
            f"q_lim~2^{q_lim.bit_length()-1}, gain={q_lim / old_lim:.3e}x"
        )

    verify_small_field_witness()
    print("ALL CarbonListConstBaseObstructions checks passed!")


if __name__ == "__main__":
    main()
