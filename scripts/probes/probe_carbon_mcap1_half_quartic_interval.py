#!/usr/bin/env python3
"""Exact integer audit for CarbonMCAP1HalfQuarticInterval.

Verifies the unified triple-jet quartic surface (s_surf = 800, v_surf = 4, r_surf = 3)
and Taxicab-CRT piecewise-chord unrestricted auxiliary (mu = 288, s = 245,000,000,
w_mid = 2,195,998,218) at e0 = 286,040,499 (t0 = 787,701,325), covering:
  1. Unconditional kernel-checked second-prime half-rate MCA safety floor
     286,040,500 / 2^30 (+3,527,043 errors above HalfRatePopulationCover).
  2. Unconditional kernel-checked first-prime half-rate 4-collinear-head cover and
     four-head coincidence-multiplicity score bound across all 17,605,043 steps
     e in [268,435,457, 286,040,499].
"""
from __future__ import annotations

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math

N_LEN = 1073741824
K_HALF = 536870912
D_HALF = 536870911
E_LO = 268435457
E0 = 286040499
J_MAX = E0 - E_LO
T0 = N_LEN - E0

P_PRIME_1 = (1 << 30) * ((1 << 128) + 192) + 1
# `PrizeShapePrimeP30Second.P = 2^30 * (2 * 2^128 + 13) + 1`.
P_PRIME_2 = (1 << 30) * ((1 << 129) + 13) + 1
assert P_PRIME_1 == 365375409332725729550921208179070755120141565953
assert P_PRIME_2 == 730750818665451459101842416358141509841924915201


def closed(r: int, d: int, v: int, layers: int) -> int:
    return (
        6 * layers * (r + 1) * v
        - 3 * (v + (r + 1) * d) * layers * (layers - 1)
        + d * layers * (layers - 1) * (2 * layers - 1)
    )


def six_cap(r: int, d: int, v: int, num_layers: int) -> int:
    return 6 * sum((r + 1 - j) * max(v - j * d, 0) for j in range(num_layers))


def main() -> None:
    assert J_MAX == 17605042
    assert T0 == 787701325

    # 1. Triple-jet quartic interpolant (s_surf = 800, v_surf = 4, r_surf = 3) at t0 = 787,701,325.
    s_surf, v_surf, r_surf = 800, 4, 3
    rows_per_site = sum((r_surf - j) * (s_surf + 1 - j) for j in range(r_surf))
    total_rows = N_LEN * rows_per_site
    total_cols = sum((s_surf + 1 - j) * max(r_surf * T0 - j * D_HALF, 0) for j in range(v_surf + 1))
    assert rows_per_site == 4802
    assert total_cols - total_rows == 262271497

    # 2. Taxicab CRT mu = 288 (6 * 288 + 1 = 1729 = 7 * 13 * 19):
    # Simultaneous denominator-1 tangent chords at r0 = 1, 2, 3.
    mu = 288
    assert 6 * mu + 1 == 7 * 13 * 19
    s_aux = 245000000
    m_tot = 800
    j_val = 422
    n_cap = j_val + 1
    u_cut = mu * T0
    a_tri = mu * (mu + 1) // 2
    b_rem = s_aux + 1 - m_tot
    assert a_tri == 41616
    assert b_rem == 244999201
    assert (n_cap - 1) * D_HALF <= u_cut <= n_cap * D_HALF

    chords = {
        1: (41, 247),
        2: (22, 399),
        3: (15, 546),
    }
    for r0, (slope, intercept) in chords.items():
        for r_ord in range(5):
            k_cost = ((mu - r_ord) * (mu - r_ord + 1) // 2) * b_rem
            ch = r_ord * (3 * r_ord - 2)
            assert a_tri * (s_aux + 1) <= k_cost + m_tot * a_tri + b_rem * (slope * ch + intercept)
            if r_ord in (r0, r0 + 1):
                assert a_tri * (s_aux + 1) == k_cost + m_tot * a_tri + b_rem * (slope * ch + intercept)

    w_mid = 2195998218
    assert 4 * D_HALF < w_mid < 3 * T0 - 1

    expected_layers = [
        (2, 1, 2 * D_HALF, 421),
        (2, 1, 3 * T0 - 1, 419),
        (3, 2, 3 * D_HALF, 420),
        (3, 2, 3 * T0 - 1, 419),
        (4, 2, 4 * D_HALF, 419),
        (4, 2, w_mid, 419),
        (4, 3, w_mid, 419),
        (4, 3, 3 * T0 - 1, 419),
    ]
    for b_deg, r0, w_wt, l_shift in expected_layers:
        slope, intercept = chords[r0]
        v_shift = u_cut - w_wt
        assert (l_shift - 1) * D_HALF <= v_shift <= l_shift * D_HALF
        c_u = six_cap(s_aux, D_HALF, u_cut, n_cap)
        c_w = six_cap(s_aux - b_deg, D_HALF, v_shift, n_cap)
        assert c_u == closed(s_aux, D_HALF, u_cut, n_cap)
        assert c_w == closed(s_aux - b_deg, D_HALF, v_shift, l_shift)
        bud = c_u - c_w - 6 * (
            N_LEN * (m_tot * a_tri)
            + b_rem * (slope * ((6 * b_deg - 2) * w_wt - 3 * b_deg * b_deg * D_HALF) + intercept * N_LEN)
        )
        assert bud > 0

    per_deg_nl = 245168378
    for b_deg in (2, 3, 4):
        cap_b = b_deg * s_aux + j_val * (m_tot - b_deg)
        assert cap_b <= b_deg * per_deg_nl

    # 3. Linear secant extraction at q = 10000, m_lin = 799 (N_sec = 10800).
    q_sec, m_lin = 10000, 799
    n_sec = q_sec + m_lin + 1
    assert n_sec == 10800
    u_min = math.ceil((n_sec * T0 - (m_lin + 1) * N_LEN) / q_sec)
    assert (q_sec - 3 * m_lin) * u_min > q_sec * D_HALF

    # 4. Second-prime floor upgrade: 4 * 286,040,500 <= 2^31 <= P_PRIME_2 // 2^128.
    assert per_deg_nl <= E0 + 1
    assert 4 * (E0 + 1) == 1144162000 <= (1 << 31)
    assert P_PRIME_2 // (1 << 128) == (1 << 31)
    assert 8 * m_tot + 4 == 6404 < P_PRIME_2
    assert 6404 < P_PRIME_1

    # 5. First-prime 4-head extraction, core size >= t - 1, collinearity, nonconstant direction.
    for h_cnt in range(4):
        rem = (4 - h_cnt) * per_deg_nl if h_cnt <= 2 else (n_sec - 1)
        assert h_cnt * (E0 + 1) + rem < N_LEN

    min_pts = (N_LEN + 1) - 3 * (E0 + 1)
    assert min_pts == 215620325
    assert min_pts * 2 + (T0 - 2) > N_LEN
    assert 3 * (T0 - 1) - N_LEN > 2 * K_HALF - 2
    holes_max = N_LEN - (2 * (T0 - 1) - D_HALF)
    assert 1 + 4 * holes_max < N_LEN

    # 6. Four-head coincidence-multiplicity score & minimum reduced degree.
    # The master inequality with |G| >= n + 1, s_dir >= 1 and sum fiberExcess <= 6 m' gives
    #   10 m' >= (n + 1) + 12 (t - 1) + 8 - (4 n + 8 d) = 2,147,483,641 - 12 j   (t = 805,306,367 - j).
    # The Lean theorem `four_head_min_reduced_degree` states the slightly weaker (still valid)
    # constant 2,147,483,621 - 12 j, hence m' >= 193,622,312 on the interval and m' >= 214,748,363
    # at j = 0; the sharp values from this count are 193,622,314 and 214,748,365.
    rhs_const = 4 * N_LEN + 8 * D_HALF
    lean_const = 2147483621
    lhs_at_e0 = (N_LEN + 1) + 12 * (T0 - 1) + 8
    min_10m_at_e0 = lhs_at_e0 - rhs_const
    assert min_10m_at_e0 == 2147483641 - 12 * J_MAX == 1936223137
    assert lean_const - 12 * J_MAX == 1936223117 <= min_10m_at_e0
    assert (lean_const - 12 * J_MAX + 9) // 10 == 193622312
    assert (min_10m_at_e0 + 9) // 10 == 193622314

    lhs_at_elo = (N_LEN + 1) + 12 * (N_LEN - E_LO - 1) + 8
    min_10m_at_elo = lhs_at_elo - rhs_const
    assert min_10m_at_elo == 2147483641
    assert lean_const <= min_10m_at_elo
    assert (lean_const + 9) // 10 == 214748363
    assert (min_10m_at_elo + 9) // 10 == 214748365

    print("PASS: all CarbonMCAP1HalfQuarticInterval integer checks verified.")


if __name__ == "__main__":
    main()
