#!/usr/bin/env python3
"""Exact integer audit for CarbonMCAP1QuarterCubicInterval.

Verifies all dimension, tangent-chord, resultant-population, secant-selection,
core-shortfall, and root-score arithmetic across all 12,423,466 quarter-rate
Hamming error counts e in [447392428, 459815893] on length-2^30 codes.
"""
from __future__ import annotations

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math

N_LEN = 1073741824
K_DIM = 268435456
D_DEG = 268435455
E_LO = 447392428
E_HI = 459815893
J_MAX = E_HI - E_LO
T0 = N_LEN - E_HI

P_PRIME_1 = (1 << 30) * ((1 << 128) + 192) + 1


def closed(r: int, d: int, v: int, layers: int) -> int:
    return (
        6 * layers * (r + 1) * v
        - 3 * (v + (r + 1) * d) * layers * (layers - 1)
        + d * layers * (layers - 1) * (2 * layers - 1)
    )


def six_cap(r: int, d: int, v: int, num_layers: int) -> int:
    return 6 * sum((r + 1 - j) * max(v - j * d, 0) for j in range(num_layers))


def main() -> None:
    assert J_MAX == 12423465
    assert T0 == 613925931

    # 1. Double-jet cubic interpolant (s_surf = 58, v_surf = 3, r_surf = 2) at t0 = 613,925,931.
    s_surf, v_surf, r_surf = 58, 3, 2
    rows_per_site = sum((r_surf - j) * (s_surf + 1 - j) for j in range(r_surf))
    total_rows = N_LEN * rows_per_site
    total_cols = sum((s_surf + 1 - j) * max(r_surf * T0 - j * D_DEG, 0) for j in range(v_surf + 1))
    assert rows_per_site == 176
    assert total_rows == 188978561024
    assert total_cols == 191137873560
    assert total_cols - total_rows == 2159312536

    # 2. Unrestricted auxiliary budget at mu = 253, s = 30,000,000, m = 58, J = 578 (N = 579).
    mu = 253
    s_aux = 30000000
    m_tot = 58
    j_val = 578
    n_cap = j_val + 1
    u_cut = mu * T0
    a_tri = mu * (mu + 1) // 2
    b_rem = s_aux + 1 - m_tot
    assert a_tri == 32131
    assert b_rem == 29999943
    assert (n_cap - 1) * D_DEG <= u_cut <= n_cap * D_DEG

    # Denominator-free tangent chord through r = 1 and r = 2 (exact since 253 == 1 mod 7).
    for r_ord in range(4):
        k_cost = ((mu - r_ord) * (mu - r_ord + 1) // 2) * b_rem
        ch = r_ord * (3 * r_ord - 2)
        assert (s_aux + 1) * a_tri <= k_cost + m_tot * a_tri + b_rem * (36 * ch + 217)
        if r_ord in (1, 2):
            assert (s_aux + 1) * a_tri == k_cost + m_tot * a_tri + b_rem * (36 * ch + 217)

    # Check all four weight endpoints for b in {2, 3}.
    expected_layers = {
        (2, 2 * D_DEG): 577,
        (2, 2 * T0 - 1): 575,
        (3, 3 * D_DEG): 576,
        (3, 2 * T0 - 1): 575,
    }
    for (b_deg, w_wt), l_shift in expected_layers.items():
        v_shift = u_cut - w_wt
        assert (l_shift - 1) * D_DEG <= v_shift <= l_shift * D_DEG
        c_u = six_cap(s_aux, D_DEG, u_cut, n_cap)
        c_w = six_cap(s_aux - b_deg, D_DEG, v_shift, n_cap)
        assert c_u == closed(s_aux, D_DEG, u_cut, n_cap)
        assert c_w == closed(s_aux - b_deg, D_DEG, v_shift, l_shift)
        bud = c_u - c_w - 6 * (
            N_LEN * (m_tot * a_tri)
            + b_rem * (36 * ((6 * b_deg - 2) * w_wt - 3 * b_deg * b_deg * D_DEG) + 217 * N_LEN)
        )
        assert bud > 0

    # Nonlinear section caps b * s_aux + J * (m_tot - b).
    cap_b2 = 2 * s_aux + j_val * (m_tot - 2)
    cap_b3 = 3 * s_aux + j_val * (m_tot - 3)
    assert cap_b2 == 60032368
    assert cap_b3 == 90031790

    # 3. Value-linear secant extraction at q = 578, m_lin = 57 (N_sec = 636).
    q_sec, m_lin = 578, 57
    n_sec = q_sec + m_lin + 1
    assert n_sec == 636
    u_min = math.ceil((n_sec * T0 - (m_lin + 1) * N_LEN) / q_sec)
    assert (q_sec - 3 * m_lin) * u_min > q_sec * D_DEG

    # 4. Three-head extraction, core shortfall, and collinearity at worst endpoint e = 459,815,893.
    assert 2 * (E_HI + 1) + cap_b3 == 1009663578 < N_LEN
    min_head_pts = (N_LEN + 1) - 2 * (E_HI + 1)
    assert min_head_pts == 154110037
    # Core size >= t - 2 from single-head packing, then >= t - 1 from global fresh-site budget.
    assert min_head_pts * 3 + (T0 - 3) > N_LEN
    max_holes_from_t_sub_2 = N_LEN + 3 * D_DEG - 3 * (T0 - 2)
    assert max_holes_from_t_sub_2 == 37270402
    assert (N_LEN + 1) + min_head_pts > N_LEN + 2 * max_holes_from_t_sub_2
    assert 3 * (T0 - 2) - N_LEN > 2 * K_DIM - 2
    # Constant primitive direction impossible: 1 + 3 * U^c < N_LEN.
    max_holes_from_t_sub_1 = N_LEN + 3 * D_DEG - 3 * (T0 - 1)
    assert 1 + 3 * max_holes_from_t_sub_1 < N_LEN

    # 5. Root-score & first-prime budget arithmetic across [0, J_MAX].
    assert (E_LO + J_MAX) + (626349395 - J_MAX) + 1 == N_LEN
    assert 3 * N_LEN + 3 * D_DEG - 6 * 626349395 == 268435467
    assert (N_LEN + 1) + 3 - 268435467 == 805306361
    assert 805306361 - 6 * J_MAX == 730765571
    assert (1073741826 + 6 * J_MAX) ** 2 < P_PRIME_1
    assert N_LEN * (1 << 128) <= P_PRIME_1 < (N_LEN + 1) * (1 << 128)

    print("PASS: all CarbonMCAP1QuarterCubicInterval integer checks verified.")


if __name__ == "__main__":
    main()
