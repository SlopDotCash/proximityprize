#!/usr/bin/env python3
"""
Reproducible Exact Rational Polytope-Farkas & Final50Order Certificate Generator
for Prime-Field d = 1 Beyond-Johnson List Decoding (Rate 1/8 & Rate 1/16, n = 2^30).

Produces and 100%-exact-Fraction-verifies:
1. Exact Final50Order weighted cofactor cutoffs (m_pri = 400, s_pri = 140) covering:
   - ALL irreducible factors with Y_1-degree d_f >= 2, and
   - ALL irreducible factors with d_f = 1 and omega = (W_f + 1)/w >= omega_cut
     (5.6 for Rate 1/8 at e = 694,116,763; 6.6 for Rate 1/16 at e = 805,306,371).
2. Exact discrete quotient-contact affine lower bounds V0 + V1 * omega <= k_disc(m_q, s_q, omega)
   for (m_q = 500, s_q = 32) on Rate 1/8 and (m_q = 400, s_q = 28) on Rate 1/16.
3. Exact pure-Nat-checkable single-interval 5D polytope-Farkas dual certificates for EVERY
   discrete factorization signature (da, db, d1, has_rep) — 66 signatures for Rate 1/8 and
   112 signatures for Rate 1/16 (178 total, 0 bisection, 0 tail truncation, 0 fails).
4. The value L_total of the written list-size formula
   g_roots + 2 * max(L_cs + 60, res_q, res_pri) at n = 2^30 (9,292 and 12,020).

Scope: the LP is solved in floating point (numpy) and only proposes a dual vector; every
acceptance check in `check_cert_pure_nat` is exact integer arithmetic and mirrors Lean's
`DrdosFarkasClosure.checkPolytopeCert` (with nu_neg = 0). The script checks arithmetic inside the
abstract model only. It does NOT verify that the model describes Reed-Solomon list decoding, so
L_total is not an established list-size bound; see
docs/research/proximity-gap/drdos-prime-list-closure.md.
"""
import argparse
import json
import math
import os
from fractions import Fraction
import numpy as np

N = 1 << 30
B1 = N


def res_ord_exact(df: int, mf: int, dg: int, mg: int) -> int:
    p = min(df, mf)
    q = min(dg, mg)
    return dg * (mf - p) + df * (mg - q) + p * q


def psi_true(k: int, da: int, db: int) -> int:
    if k == 0:
        return 0
    if da == 0:
        return db * (1 if k == 1 else k - 1)
    if db == 0:
        return da * k
    if k == 1:
        return 1
    bonus = (db - da) if (k == da + 1 and da < db) else 0
    return res_ord_exact(da, k - 1, db, k - 1) + bonus


def psi_discA_biMult(s: int, d1: int) -> int:
    if d1 == 0 or s == 0:
        return 0
    return res_ord_exact(d1, s, d1 - 1, s - 1)


def psi_discA(k: int, d1: int) -> int:
    if k <= 1 or d1 == 0:
        return 0
    bonus = 1 if k <= d1 + 1 else 0
    return res_ord_exact(d1, k - 1, d1 - 1, k - 2) + bonus


def multA(k: int, j: int) -> int:
    if k == 0:
        return 0
    if k == j + 1:
        return 1
    return max(0, k - 1 - j)


def multB(k: int, j: int) -> int:
    if k == 0:
        return 0
    if k == 1 and j == 0:
        return 1
    return max(0, k - 1 - j)


def ordA_uni(k: int, da: int) -> int:
    return multA(k, da)


def ordB_uni(k: int, db: int) -> int:
    if k == 0:
        return 0
    if db == 0:
        return k
    return max(0, k - 1 - db)


def exact_ld_rank_d1(m: int, s: int) -> int:
    if m <= 0 or s < 0:
        return 0
    tot = 0
    for i in range(m):
        js = np.arange(i + s + 1)
        rows = np.minimum(m - 1 - i, js) + 1
        cols = np.minimum(i, js) - np.maximum(0, js - s) + 1
        tot += int(np.minimum(rows, cols).sum())
    return tot


def exact_dim_d1(s: int, w: int, D_cut: int) -> int:
    if s < 0 or D_cut <= 0:
        return 0
    dim = 0
    for b1 in range(s + 1):
        rem = D_cut - (w - 1) * b1
        if rem <= 0:
            break
        b0max = (rem - 1) // w
        dim += (b0max + 1) * rem - w * b0max * (b0max + 1) // 2
    return dim


def final50_rhs(m_pri: int, s_pri: int, w: int, A: int, df: int, Wf: int) -> int:
    D_pri = m_pri * A
    lw = A - w + 1
    rhs = 0
    Kmax = (D_pri - 1) // lw
    for lay in range(Kmax + 1):
        a = lay + 1
        if a * df > s_pri:
            break
        Tk = D_pri - 1 - lay * lw
        if a * Wf > Tk:
            break
        remW = Tk - a * Wf
        S = s_pri - a * df
        cnt = 0
        for b1 in range(S + 1):
            r = remW - (w - 1) * b1
            if r < 0:
                break
            cnt += r // w + 1
        rhs += lw * cnt
    return rhs


def simplex_max(c, A_ub, b_ub):
    c = np.asarray(c, dtype=np.float64)
    A_ub = np.asarray(A_ub, dtype=np.float64)
    b_ub = np.asarray(b_ub, dtype=np.float64)
    n_var = len(c)
    m = len(b_ub)
    n_slack = m
    art_rows = []
    rows = []
    rhs = []
    for i in range(m):
        row = np.zeros(n_var + n_slack)
        if b_ub[i] >= -1e-12:
            row[:n_var] = A_ub[i]
            row[n_var + i] = 1.0
            rows.append(row)
            rhs.append(max(0.0, b_ub[i]))
        else:
            row[:n_var] = -A_ub[i]
            row[n_var + i] = -1.0
            rows.append(row)
            rhs.append(-b_ub[i])
            art_rows.append(i)
    n_art = len(art_rows)
    total_cols = n_var + n_slack + n_art
    T = np.zeros((m + 1, total_cols + 1))
    basis = [-1] * m
    art_idx = 0
    for r in range(m):
        T[r, :n_var + n_slack] = rows[r]
        T[r, -1] = rhs[r]
        if r in art_rows:
            col = n_var + n_slack + art_idx
            T[r, col] = 1.0
            basis[r] = col
            art_idx += 1
        else:
            basis[r] = n_var + r

    def pivot(pr, pc):
        T[pr] /= T[pr, pc]
        for r in range(T.shape[0]):
            if r != pr and abs(T[r, pc]) > 1e-14:
                T[r] -= T[r, pc] * T[pr]
        basis[pr] = pc

    def run_simplex(active_cols):
        for _ in range(8000):
            rc = T[-1, :active_cols]
            pc = int(np.argmin(rc))
            if rc[pc] >= -1e-10:
                return True
            pr = -1
            best_ratio = 1e300
            for r in range(m):
                if T[r, pc] > 1e-11:
                    ratio = T[r, -1] / T[r, pc]
                    if ratio < best_ratio - 1e-12 or (
                        abs(ratio - best_ratio) <= 1e-12 and (pr == -1 or basis[r] < basis[pr])
                    ):
                        best_ratio = ratio
                        pr = r
            if pr == -1:
                return False
            pivot(pr, pc)
        return False

    if n_art > 0:
        T[-1, :] = 0.0
        for col in range(n_var + n_slack, total_cols):
            T[-1, col] = 1.0
        for r in range(m):
            if basis[r] >= n_var + n_slack:
                T[-1] -= T[r]
        if not run_simplex(total_cols):
            return None, None
        if abs(T[-1, -1]) > 1e-7:
            return None, None
        for r in range(m):
            if basis[r] >= n_var + n_slack:
                for col in range(n_var + n_slack):
                    if abs(T[r, col]) > 1e-10:
                        pivot(r, col)
                        break
    T[-1, :] = 0.0
    T[-1, :n_var] = -c
    for r in range(m):
        if basis[r] < n_var:
            T[-1] -= T[-1, basis[r]] * T[r]
    if not run_simplex(n_var + n_slack):
        return None, None
    x = np.zeros(n_var)
    for r in range(m):
        if basis[r] < n_var:
            x[basis[r]] = max(0.0, T[r, -1])
    return float(T[-1, -1]), x


def simplex_max_robust(c, A_ub, b_ub, seed=0):
    rng = np.random.RandomState(seed)
    b_arr = np.asarray(b_ub, dtype=np.float64)
    for eps in [0.0, 1e-8, 1e-7, 1e-6]:
        b_try = b_arr + (eps * rng.uniform(0.1, 1.0, size=len(b_arr)) if eps > 0 else 0.0)
        val, x = simplex_max(c, A_ub, b_try)
        if val is not None:
            return val, x
    return None, None


def polytope_vertices_scaled(om_lo_num: int, om_hi_num: int, om_den: int,
                             d1: int, dE: int, has_rep: bool):
    """Exact integer vertices scaled by vScale = 2 * om_den: (omS, wUniS, w1S, wMS, wES)."""
    S = 2 * om_den
    verts = []
    for om_num in [om_lo_num, om_hi_num]:
        omS = 2 * om_num
        waS = omS - S
        if not has_rep:
            assert d1 * S <= waS
            verts.append((omS, waS - d1 * S, d1 * S, 0, 0))
            if waS > d1 * S:
                verts.append((omS, 0, waS, 0, 0))
        else:
            assert (d1 + dE) * S <= waS
            remS = waS - d1 * S
            dES = dE * S
            dE_half_S = dE * om_den  # (dE / 2) * (2 * om_den)
            rem_half_S = remS // 2   # Exact because omS, S, d1*S are all even!
            assert remS % 2 == 0
            verts.append((omS, remS - dES, d1 * S, S, dES))
            verts.append((omS, remS - dES, d1 * S, dE_half_S, dES))
            verts.append((omS, 0, waS - dES, S, dES))
            verts.append((omS, 0, waS - dES, dE_half_S, dES))
            verts.append((omS, 0, d1 * S, S, remS))
            verts.append((omS, 0, d1 * S, rem_half_S, remS))
    return verts


def gen_states(da: int, db: int, d1: int, has_rep: bool):
    dE = da - d1
    R_max = max(2, dE)
    K_cut = max(da, db) + 3
    states = []
    for k in range(K_cut + 1):
        req = 1 if k == 1 else max(0, k - 1)
        for u in range(req + 2):
            m_max = (req // 2) + 1 if has_rep else 0
            for m in range(m_max + 1):
                if k >= 1 and u == 0 and m == 0 and d1 == 0:
                    continue
                if m == 0:
                    e_list = [0]
                else:
                    e_lo = 2 * m
                    e_hi = min(max(req - u, 2 * m), R_max * m)
                    e_list = list(range(e_lo, max(e_lo, e_hi) + 1))
                for ev in e_list:
                    sv = max(0, req - u - ev)
                    states.append((k, u, m, ev, sv))
    return states, K_cut


def row_caps(da: int, db: int, d1: int, has_rep: bool):
    dE = da - d1
    caps = [0, 0]
    if has_rep:
        caps += [dE // 2, 0, dE, 0]
    caps += [d1, 0]
    if d1 >= 1:
        caps.append(0)
    caps += [da - j for j in range(da)] + [0]
    caps += [db - j for j in range(db)] + [0]
    return caps


def a_row_scaled(alpha_num: int, alpha_den: int, da: int, db: int, d1: int, has_rep: bool, st):
    """Exact Nat numerators over denominator alpha_den."""
    k, u, m, ev, sv = st
    dE = da - d1
    row = [psi_true(k, da, db) * alpha_den, u * alpha_den]
    if has_rep:
        dM_cap = dE // 2
        row += [
            alpha_num * min(m, dM_cap),
            max(0, m - dM_cap) * alpha_den,
            alpha_num * min(ev, dE),
            max(0, ev - dE) * alpha_den,
        ]
    row += [alpha_num * min(sv, d1), max(0, sv - d1) * alpha_den]
    if d1 >= 1:
        disc_v = psi_discA(k, d1) if (u == 0 and m == 0) else psi_discA_biMult(sv, d1)
        row.append(disc_v * alpha_den)
    for j in range(da):
        row.append(alpha_num * min(multA(k, j), da - j))
    row.append(ordA_uni(k, da) * alpha_den)
    for j in range(db):
        row.append(alpha_num * min(multB(k, j), db - j))
    row.append(ordB_uni(k, db) * alpha_den)
    return row


def pure_k_row_scaled(alpha_num: int, alpha_den: int, da: int, db: int, d1: int, has_rep: bool, k: int):
    row = [psi_true(k, da, db) * alpha_den, 0]
    if has_rep:
        row += [0, 0, 0, 0]
    row += [0, 0]
    if d1 >= 1:
        row.append(0)
    for j in range(da):
        row.append(alpha_num * min(multA(k, j), da - j))
    row.append(ordA_uni(k, da) * alpha_den)
    for j in range(db):
        row.append(alpha_num * min(multB(k, j), db - j))
    row.append(ordB_uni(k, db) * alpha_den)
    return row


def tail_indices(da: int, db: int, d1: int, has_rep: bool):
    idx_ordA = 2 + (4 if has_rep else 0) + 2 + (1 if d1 >= 1 else 0) + da
    idx_ordB = idx_ordA + 1 + db
    return idx_ordA, idx_ordB


def b_row_scaled(om_den: int, da: int, db: int, d1: int, has_rep: bool, V):
    """Exact Nat numerators over denominator (2 * om_den * rho_den)."""
    S = 2 * om_den
    omS, wUniS, w1S, wMS, wES = V
    waS = omS - S
    wbS = omS
    dE = da - d1
    row = [da * wbS + db * waS - da * db * S, wUniS]
    if has_rep:
        row += [wMS, wMS - S, wES, wES - dE * S]
    row += [w1S, w1S - d1 * S]
    if d1 >= 1:
        row.append((2 * d1 - 1) * w1S - d1 * d1 * S)
    for j in range(da):
        row.append(waS - j * S)
    row.append(waS - da * S)
    for j in range(db):
        row.append(wbS - j * S)
    row.append(wbS - db * S)
    assert all(x >= 0 for x in row), f"Negative b_row entry: {row}"
    return row


def check_cert_pure_nat(cfg, cert):
    """Exact mirror of Lean's pure-Nat checkPolytopeCert."""
    rho_den = cfg["rho_den"]
    alpha_num, alpha_den = cfg["alpha_num"], cfg["alpha_den"]
    v0_num, v1_num, v_den = cfg["v0_num"], cfg["v1_num"], cfg["v_den"]
    om_max_num, om_max_den = cfg["om_max_num"], cfg["om_max_den"]
    S = 2 * om_max_den

    da, db, d1, has_rep = cert["da"], cert["db"], cert["d1"], cert["has_rep"]
    lam_den = cert["lam_den"]
    lam_nums = cert["lam_nums"]
    nu_pos, nu_neg, nu_den = cert["nu_pos"], cert["nu_neg"], cert["nu_den"]
    sl_num, sl_den = cert["slack_num"], cert["slack_den"]
    mcs_num = cert["mcs_num"]

    caps = row_caps(da, db, d1, has_rep)
    R = len(caps)
    assert len(lam_nums) == R
    assert lam_den > 0 and nu_den > 0 and sl_num > 0 and sl_den > 0
    assert mcs_num == sum(lam_nums[r] * caps[r] for r in range(R))

    # 1. Tail check: lam_den <= lam[0]*(da+db) + lam[idx_ordA] + lam[idx_ordB]
    idxA, idxB = tail_indices(da, db, d1, has_rep)
    assert lam_den <= lam_nums[0] * (da + db) + lam_nums[idxA] + lam_nums[idxB]

    # 2. Finite states + pure-k base check
    states, K_cut = gen_states(da, db, d1, has_rep)
    la_den = lam_den * alpha_den
    for st in states:
        ar = a_row_scaled(alpha_num, alpha_den, da, db, d1, has_rep, st)
        dot = sum(lam_nums[r] * ar[r] for r in range(R))
        assert (st[0] * nu_den + nu_neg) * la_den <= nu_pos * la_den + nu_den * dot
    pkr = pure_k_row_scaled(alpha_num, alpha_den, da, db, d1, has_rep, K_cut)
    dot_pk = sum(lam_nums[r] * pkr[r] for r in range(R))
    assert (K_cut * nu_den + nu_neg) * la_den <= nu_pos * la_den + nu_den * dot_pk

    # 3. Vertex checks
    om_lo_int = max(1, da + 1, db)
    om_lo_num = om_lo_int * om_max_den
    verts = polytope_vertices_scaled(om_lo_num, om_max_num, om_max_den, d1, da - d1, has_rep)
    b_den = lam_den * S * rho_den
    # Need: (nu_pos - nu_neg)/nu_den + dot_b / b_den + sl_num/sl_den <= (v0_num*S + v1_num*omS)/(v_den*S)
    # Multiply by nu_den * b_den * sl_den * v_den:
    for V in verts:
        br = b_row_scaled(om_max_den, da, db, d1, has_rep, V)
        dot_b = sum(lam_nums[r] * br[r] for r in range(R))
        omS = V[0]
        lhs = (
            nu_pos * b_den * sl_den * v_den
            + dot_b * nu_den * sl_den * v_den
            + sl_num * nu_den * b_den * v_den
        )
        rhs = (
            (v0_num * S + v1_num * omS) * nu_den * lam_den * rho_den * sl_den
            + nu_neg * b_den * sl_den * v_den
        )
        assert lhs <= rhs, f"Vertex check failed for {(da, db, d1, has_rep)} at {V}: {lhs} > {rhs}"

    # 4. Ratio bound check: mcs_num / lam_den <= (ratio_num / ratio_den) * (sl_num / sl_den)
    r_num, r_den = cfg["ratio_num"], cfg["ratio_den"]
    assert mcs_num * sl_den * r_den <= r_num * lam_den * sl_num


def generate_rate(name, rho_den, k_code, e_J1, m0, s0, m_pri, s_pri, m_q, s_q,
                  om_max_num, om_max_den, ratio_cap):
    w = k_code - 1
    A = N - e_J1
    alpha_exact = Fraction(A, N)
    alpha_den = 100000
    alpha_num = math.floor(alpha_exact * alpha_den)
    # Simplify alpha_num/alpha_den? Keep alpha_den clean!
    g_a = math.gcd(alpha_num, alpha_den)
    alpha_num //= g_a
    alpha_den //= g_a

    # 1. Exact Final50Order weighted cofactor verification!
    D_pri = m_pri * A
    src_pri = exact_dim_d1(s_pri, w, D_pri) - N * exact_ld_rank_d1(m_pri, s_pri)
    rhs_df2 = final50_rhs(m_pri, s_pri, w, A, 2, 2 * w - 2)
    W_cut = math.ceil(Fraction(om_max_num, om_max_den) * w) - 1
    rhs_df1 = final50_rhs(m_pri, s_pri, w, A, 1, W_cut)
    assert src_pri > rhs_df2, f"{name}: Final50Order df>=2 failed"
    assert src_pri > rhs_df1, f"{name}: Final50Order om>={om_max_num}/{om_max_den} failed"

    # 2. Exact discrete quotient-contact V0, V1!
    D_q = m_q * A
    r_full = exact_ld_rank_d1(m_q, s_q)
    r_s1_0 = exact_ld_rank_d1(m_q, s_q - 1)
    r_s1_1 = exact_ld_rank_d1(m_q - 1, s_q - 1)
    R0 = r_full - r_s1_0
    R1 = r_s1_0 - r_s1_1
    dim_full = exact_dim_d1(s_q, w, D_q)
    om_hi_F = Fraction(om_max_num, om_max_den)
    y0 = Fraction(dim_full - exact_dim_d1(s_q - 1, w, D_q - w + 1) - N * R0, N * R1)
    y1 = Fraction(dim_full - exact_dim_d1(s_q - 1, w, D_q - int(om_hi_F * w) + 1) - N * R0, N * R1)
    V1_raw = (y1 - y0) / (om_hi_F - 1)
    v_den = 10000
    v1_num = math.floor(V1_raw * v_den)
    V1_F = Fraction(v1_num, v_den)
    v0_num = math.floor((min(y0 - V1_F, y1 - V1_F * om_hi_F) - Fraction(1, 10000)) * v_den)
    V0_F = Fraction(v0_num, v_den)

    cfg = {
        "name": name,
        "rho_den": rho_den,
        "k_code": k_code,
        "e_J1": e_J1,
        "alpha_num": alpha_num,
        "alpha_den": alpha_den,
        "v0_num": v0_num,
        "v1_num": v1_num,
        "v_den": v_den,
        "om_max_num": om_max_num,
        "om_max_den": om_max_den,
        "m0": m0, "s0": s0,
        "m_pri": m_pri, "s_pri": s_pri,
        "src_pri": src_pri, "rhs_df2": rhs_df2, "rhs_df1": rhs_df1,
        "m_q": m_q, "s_q": s_q, "R0": R0, "R1": R1,
        "ratio_num": ratio_cap, "ratio_den": 1,
    }

    da_max = (om_max_num // om_max_den) - 1
    db_max = om_max_num // om_max_den
    S = 2 * om_max_den
    rho_F = Fraction(1, rho_den)
    alpha_F = Fraction(alpha_num, alpha_den)

    certs = []
    max_ratio = Fraction(0)
    min_slack = Fraction(100)
    for da in range(da_max + 1):
        for db in range(db_max + 1):
            sigs = [(da, db, da, False)] + [(da, db, d1, True) for d1 in range(max(0, da - 1))]
            for (_, _, d1, has_rep) in sigs:
                states, K_cut = gen_states(da, db, d1, has_rep)
                caps = row_caps(da, db, d1, has_rep)
                R = len(caps)
                om_lo_num = max(1, da + 1, db) * om_max_den
                verts = polytope_vertices_scaled(om_lo_num, om_max_num, om_max_den, d1, da - d1, has_rep)
                a_rows = [a_row_scaled(alpha_num, alpha_den, da, db, d1, has_rep, st) for st in states]
                pk_r = pure_k_row_scaled(alpha_num, alpha_den, da, db, d1, has_rep, K_cut)
                b_rows = [b_row_scaled(om_max_den, da, db, d1, has_rep, V) for V in verts]
                idxA, idxB = tail_indices(da, db, d1, has_rep)

                # Solve LP maximizing slack
                n_var = 2 + R + 1
                c = np.zeros(n_var)
                c[-1] = 1.0
                seen = set()
                A_ub = []
                b_ub = []
                for i, st in enumerate(states):
                    key = (st[0], tuple(a_rows[i]))
                    if key in seen:
                        continue
                    seen.add(key)
                    row = np.zeros(n_var)
                    row[0] = -1.0
                    row[1] = 1.0
                    for r in range(R):
                        row[2 + r] = -a_rows[i][r] / alpha_den
                    A_ub.append(row)
                    b_ub.append(-float(st[0]))
                row = np.zeros(n_var)
                row[0] = -1.0
                row[1] = 1.0
                for r in range(R):
                    row[2 + r] = -pk_r[r] / alpha_den
                A_ub.append(row)
                b_ub.append(-float(K_cut))
                row = np.zeros(n_var)
                row[2 + 0] = -float(da + db)
                row[2 + idxA] = -1.0
                row[2 + idxB] = -1.0
                A_ub.append(row)
                b_ub.append(-1.0)
                for vi, V in enumerate(verts):
                    row = np.zeros(n_var)
                    row[0] = 1.0
                    row[1] = -1.0
                    for r in range(R):
                        row[2 + r] = b_rows[vi][r] / (S * rho_den)
                    row[-1] = 1.0
                    A_ub.append(row)
                    b_ub.append(float(V0_F + V1_F * Fraction(V[0], S)))
                row = np.zeros(n_var)
                row[-1] = 1.0
                A_ub.append(row)
                b_ub.append(5.0)
                val, x = simplex_max_robust(c, A_ub, b_ub, seed=da * 100 + db * 10 + d1)
                assert val is not None and val > 0, f"LP failed on {name} {(da, db, d1, has_rep)}"

                # Round to compact integers satisfying BOTH positive slack AND ratio <= ratio_cap!
                chosen = None
                for lam_den in [20, 50, 100, 200, 500, 1000, 2000]:
                    lam_nums = [max(0, math.ceil(x[2 + r] * lam_den)) for r in range(R)]
                    ts = lam_nums[0] * (da + db) + lam_nums[idxA] + lam_nums[idxB]
                    if ts < lam_den:
                        lam_nums[idxA] += lam_den - ts
                    # Exact minimal valid nu_Q:
                    nu_exact = max(
                        [Fraction(states[i][0]) - Fraction(sum(lam_nums[r] * a_rows[i][r] for r in range(R)), lam_den * alpha_den)
                         for i in range(len(states))]
                        + [Fraction(K_cut) - Fraction(sum(lam_nums[r] * pk_r[r] for r in range(R)), lam_den * alpha_den)]
                    )
                    # Try compact nu_den (rounding nu UP so state constraints remain valid!)
                    for nu_den in [100, 500, 2000, 10000, nu_exact.denominator]:
                        nu_int = math.ceil(nu_exact * nu_den)
                        nu_F = Fraction(nu_int, nu_den)
                        sl_exact = min(
                            (V0_F + V1_F * Fraction(verts[vi][0], S))
                            - (nu_F + Fraction(sum(lam_nums[r] * b_rows[vi][r] for r in range(R)), lam_den * S * rho_den))
                            for vi in range(len(verts))
                        )
                        if sl_exact <= 0:
                            continue
                        mcs_num = sum(lam_nums[r] * caps[r] for r in range(R))
                        # Round slack DOWN to compact denominator!
                        for sl_den in [100, 1000, 10000, 100000, sl_exact.denominator]:
                            sl_num = math.floor(sl_exact * sl_den)
                            if sl_num <= 0:
                                continue
                            ratio_F = Fraction(mcs_num, lam_den) / Fraction(sl_num, sl_den)
                            if ratio_F <= ratio_cap:
                                chosen = {
                                    "da": da, "db": db, "d1": d1, "has_rep": has_rep,
                                    "lam_den": lam_den, "lam_nums": lam_nums,
                                    "nu_pos": max(0, nu_int), "nu_neg": max(0, -nu_int), "nu_den": nu_den,
                                    "slack_num": sl_num, "slack_den": sl_den, "mcs_num": mcs_num,
                                }
                                if ratio_F > max_ratio:
                                    max_ratio = ratio_F
                                if Fraction(sl_num, sl_den) < min_slack:
                                    min_slack = Fraction(sl_num, sl_den)
                                break
                        if chosen is not None:
                            break
                    if chosen is not None:
                        break
                assert chosen is not None, f"Rounding failed on {name} {(da, db, d1, has_rep)}"
                check_cert_pure_nat(cfg, chosen)
                certs.append(chosen)

    # Compute exact concrete L_total at e = J + 1!
    eps2 = Fraction(1, ratio_cap * ratio_cap)
    gap = rho_F - alpha_exact * alpha_exact
    L_cs = math.ceil((alpha_exact - rho_F) / (eps2 - gap))
    D0 = m0 * A
    g_roots = D0 // w
    res_pri_cap = (2 * D_pri + s_pri * D0) // w
    res_q_cap = (D_q + s_q * int(om_hi_F * w)) // w
    excl_deriv = 60
    L_per_factor = max(L_cs + excl_deriv, res_q_cap, res_pri_cap, 5)
    L_total = g_roots + 2 * L_per_factor
    cfg["L_cs"] = L_cs
    cfg["L_total"] = L_total
    cfg["certs"] = certs
    print(f"[{name}] {len(certs)}/{len(certs)} PURE-NAT CERTS VERIFIED! "
          f"min_slack=+{float(min_slack):.5f}, max_ratio={float(max_ratio):.2f} <= {ratio_cap}, "
          f"L_cs={L_cs:,}, res_q={res_q_cap:,}, res_pri={res_pri_cap:,}, L_total<={L_total:,} << B1={B1:,}!")
    return cfg


def format_lean_cert(c) -> str:
    """Emit the 11-field Lean `PolytopeCert` anonymous constructor
    `⟨da, db, d1, hasRep, lamDen, lamNums, nuPos, nuDen, slackNum, slackDen, mcsNum⟩`.

    The Lean structure has no `nuNeg` field, so a certificate with a negative `nu`
    cannot be expressed and is rejected here instead of being silently truncated.
    """
    if c["nu_neg"] != 0:
        raise ValueError(f"nu_neg != 0 is not representable in Lean PolytopeCert: {c}")
    hr = "true" if c["has_rep"] else "false"
    lams = "[" + ",".join(str(x) for x in c["lam_nums"]) + "]"
    return (f"⟨{c['da']},{c['db']},{c['d1']},{hr},{c['lam_den']},{lams},"
            f"{c['nu_pos']},{c['nu_den']},{c['slack_num']},{c['slack_den']},{c['mcs_num']}⟩")


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--emit-lean", type=str, default=None)
    ap.add_argument("--emit-json", type=str, default=None)
    args = ap.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")

    # Validate emit paths before the expensive generation: an empty
    # path used to be silently ignored (no file, exit 0), the same
    # path for both flags let the Lean output overwrite the JSON,
    # and a path in a missing directory failed only afterwards.
    for flag, path in (("--emit-json", args.emit_json),
                       ("--emit-lean", args.emit_lean)):
        if path is None:
            continue
        if not path:
            ap.error(f"{flag} path must not be empty")
        if os.path.isdir(path) or path.endswith(os.sep):
            ap.error(f"{flag} path is a directory: {path}")
        if os.path.realpath(path) == os.path.realpath(__file__):
            ap.error(f"{flag} path would overwrite the probe source: {path}")
        parent = os.path.dirname(path) or "."
        if not os.path.isdir(parent):
            ap.error(f"{flag} parent directory does not exist: {parent}")
        if os.path.lexists(path):
            if (os.path.islink(path) or not os.path.isfile(path)
                    or os.stat(path).st_nlink > 1 or not os.access(path, os.W_OK)):
                ap.error(f"{flag} must be a writable regular file: {path}")
        elif not os.access(parent, os.W_OK | os.X_OK):
            ap.error(f"{flag} parent directory is not writable: {parent}")
    if args.emit_json is not None and args.emit_lean is not None:
        a, b = args.emit_json, args.emit_lean
        if os.path.realpath(a) == os.path.realpath(b) or (
                os.path.exists(a) and os.path.exists(b) and os.path.samefile(a, b)):
            ap.error("--emit-json and --emit-lean must be different paths")

    r8 = generate_rate("Rate 1/8", 8, N // 8, 694_116_763, 6, 2, 400, 140, 500, 32, 28, 5, 90)
    r16 = generate_rate("Rate 1/16", 16, N // 16, 805_306_371, 5, 2, 400, 140, 400, 28, 33, 5, 95)

    if args.emit_json:
        with open(args.emit_json, "w") as f:
            json.dump({"rate_1_8": r8, "rate_1_16": r16}, f)
    if args.emit_lean:
        lines = []
        for label, r in [("rateEightCerts", r8), ("rateSixteenCerts", r16)]:
            lines.append(f"def {label} : List PolytopeCert := [")
            for c in r["certs"]:
                lines.append("  " + format_lean_cert(c) + ",")
            lines[-1] = lines[-1].rstrip(",")
            lines.append("]\n")
        with open(args.emit_lean, "w") as f:
            f.write("\n".join(lines))
        print(f"Emitted Lean certificate arrays ({len(r8['certs']) + len(r16['certs'])} certs) to {args.emit_lean}")


if __name__ == "__main__":
    main()
