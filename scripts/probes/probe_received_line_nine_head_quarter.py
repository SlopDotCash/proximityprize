#!/usr/bin/env python3
"""Exact replay of the nine-head shared-degree MCA certificate; no floating arithmetic.

The JSON supplies choices only. Lean independently checks every arithmetic row
and proves the universal population bound. Interior tests below are controls;
the Lean affine-interval theorem covers every actual plane degree.
"""

import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import probe_integer_quadratic_quarter as old
from probe_fixed_hasse_population import jet_room
from probe_received_line_cofactor_quarter import decode, price, independent_price

HERE = Path(__file__).resolve().parent
N, D, BUDGET = 2**30, 2**28 - 1, 2**31


def ceildiv(a, b):
    return -(-a // b)


def affine_row(pr, p, l, b, M, t, c, jet, levels):
    s, a, r, gap = jet
    Wq = old.weight(pr, t, D, p) - 1
    W = max(0, Wq - (l - b) * D)
    debt = max(0, Wq + (N - t) * l - (pr[0] * N - pr[3] * p * c))
    R = max(0, W + (N - t) * b - debt)
    zeta = min(b - 1, R // N)
    A = max(0, (2 * b - 2) * W - b * (b - 1) * D)
    save = max(0, 2 * zeta * R - N * (zeta * (zeta + 1) + 1))
    rem = max(0, A - save)
    den = ceildiv(gap, comb(s + 2, 2) - p * comb(r + 2, 2))
    assert den > 0 and jet_room(s, a, p, r, c, t - c, gap, N, D, t)
    assert M * (M - 1) <= max(A, b)
    C = (4 * b - 2 + 2 * s * b) * den + a * (2 * b - 1) * N + s * (4 * rem * (b - 1) + 2 * W)
    K = (b * (b - 1) + s * b * (b + 1)) * den + a * b * (b - 1) * N + 2 * s * rem * b * (b - 1)
    lo = old.fallback(levels, t, W, s * (s - 1), b) if b <= s * (s - 1) else 0
    return W, C, K, den, lo, debt


def verify():
    w = json.loads((HERE / "received_line_nine_head_certificate.json").read_text())
    e, c, H, J = (w[k] for k in ("e", "c", "H", "J"))
    t = N - e
    assert c == t - e // H and H > 0 and D < t and N * D < t * t and N + 2 * D < 3 * c
    assert N < ceildiv(J * c * c, c + (J - 1) * D)
    caps = [
        max([old.head_mass(N, e, D, c, j) for j in range(J) if min(j, w["pmax"]) == p], default=0)
        for p in range(w["pmax"] + 1)
    ]
    assert caps == w["caps"]
    rows = interiors = negative = excluded = 0
    worsts = []
    independent = 0
    partitions = 0
    for p, (pr, co, L, levels, codes, alphas, betas) in enumerate(
        zip(w["prims"], w["comps"], w["Ls"], w["levels"], w["jet_codes"], w["alphas"], w["betas"])
    ):
        M = co[2]
        assert H <= L and pr[1] * M + co[1] * pr[2] <= L
        assert 1 <= M < L + 1 and old.lin_gap(N, D, t, M, L)
        for sh, env in zip((pr, co), w["envelopes"][p]):
            assert old.room(sh, env, N, D, t, c, p) and old.room(
                sh, env, N, D, t, c, p, closed=True
            )
        assert len(codes) == len(alphas) == len(betas) == pr[1] + 1
        bounds = []
        for l in range(pr[1] + 1):
            alpha, beta = alphas[l], betas[l]
            assert len(codes[l]) == l + 1 and L <= beta
            bound = caps[p] + pr[2] + alpha * M + beta * l
            assert bound <= w["bound"]
            bounds.append(bound)
            costs = [0] + [L] * l
            for b in range(2, l + 1):
                jet = decode(codes[l][b], p, t, c)
                W, C, K, den, lo, debt = affine_row(pr, p, l, b, M, t, c, jet, levels)
                assert lo <= alpha * b + beta * b
                for m in (b, M):
                    assert C * m <= den * (alpha * m + beta * b) + K, (p, l, b, m)
                s, a, r, gap = jet
                for m in sorted(
                    {
                        b,
                        M,
                        (M + b) // 2,
                        max(b, min(M, s * (s - 1) - 1)),
                        max(b, min(M, s * (s - 1))),
                        max(b, min(M, s * (s - 1) + 1)),
                    }
                ):
                    value = price(pr, p, l, b, W, m, t, c, jet, levels)
                    assert value == independent_price(pr, p, l, b, W, m, t, c, jet, levels)
                    # Independently express the unrounded affine price as a rational.
                    raw = Fraction(C * m - K, den)
                    assert raw <= alpha * m + beta * b
                    assert value <= alpha * m + beta * b
                    interiors += 1
                costs[b] = max(L, price(pr, p, l, b, W, M, t, c, jet, levels))
                negative += old.weight(pr, t, D, p) - 1 + e * l < pr[0] * N - pr[3] * p * c
                excluded += b * (2 * e + D - N) > 2 * debt
                rows += 1
            if l:
                independent = max(
                    independent,
                    caps[p] + pr[2] + max(ceildiv(l * costs[b], b) for b in range(1, l + 1)),
                )
                dp = [0]
                for k in range(1, l + 1):
                    dp.append(max(costs[b] + dp[k - b] for b in range(1, k + 1)))
                partitions = max(partitions, caps[p] + pr[2] + dp[l])
        worsts.append(max(bounds))
        print(f"p={p}: shared bound={max(bounds)}, sector={bounds.index(max(bounds))}")
    char = max((2 * pr[1] - 2) * (old.weight(pr, t, D, p) - 1) for p, pr in enumerate(w["prims"]))
    assert char == w["char"] and worsts == w["bounds"] and max(worsts) == w["bound"] <= BUDGET
    p2 = N * (2**129 + 13) + 1
    assert p2 > char and p2 // 2**128 == BUDGET
    assert negative > 0
    six_head_cap = max(old.head_mass(N, e, D, c, j) for j in range(6, J))
    six_head_bill = worsts[6] - caps[6] + six_head_cap
    assert six_head_bill > BUDGET
    assert e - 531840292 == 23708
    print(f"same p=6 prices with aggregated six-head cap: {six_head_bill} > {BUDGET}")
    print(
        f"new loss-exclusion theorem applies to {excluded} of these rows (not used by this numerical certificate)"
    )
    print(
        f"rows={rows}, interior/boundary controls={interiors}, negative parent defects={negative}"
    )
    print(f"independent-factor relaxation={independent}, integer-partition relaxation={partitions}")
    print(
        f"safety errors={e}, shared cap={w['bound']}, slack={BUDGET - w['bound']}, characteristic>{char}"
    )
    print("PASS: exact replay; all-degree and MCA quantifiers are proved separately in Lean")


if __name__ == "__main__":
    verify()
