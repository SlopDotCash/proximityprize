#!/usr/bin/env python3
"""Independent exact integer verifier for EighthCoreMultiplicityWindow.lean.

Independently checks all 40 core-conditioned mixed-Hasse surface ranks (W0-W3 x primary/companion
x h=0..4), convexity of local order drops, greedy off-T received-line multiplicity excess heights,
exhaustive (j, c, b, m) dual pricing over every integer m in [b, s2], shared-factor residual
allocations, characteristic guards over p2, and the sharpened 671,088,640 quartet/cover floors.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from dataclasses import dataclass
from math import comb

N = 2**30
K_DIM = 2**27
D = K_DIM - 1
BUDGET = 2 * N
P2 = N * (2**129 + 13) + 1

LEVELS = (
    (2, 1), (3, 2), (4, 2), (5, 3), (7, 4), (8, 5),
    (9, 5), (10, 6), (12, 7), (14, 8), (15, 9),
)


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def row_count(s: int, r: int) -> int:
    return sum((r - j) * (s + 1 - j) for j in range(r))


def col_count(s: int, v: int, w: int) -> int:
    return sum((s + 1 - a) * (w - a * D) for a in range(v + 1))


def blowup_h_base(b: int, w_val: int, t: int) -> int:
    z = max(0, w_val - t)
    return (6 * b + 2) * w_val - 3 * b * b * D - (3 * z * z) // t - 2 * z


def blowup_h_core(b: int, w_val: int, t: int, e: int, d_star: int) -> int:
    h0 = blowup_h_base(b, w_val, t)
    if b * (N - D) < d_star + N or b * D < t:
        return h0
    extra = b * (N - D) - d_star - N
    gain = min(2 * (b * D - t), (t * extra) // e)
    b2_ceil = (b * b + 3) // 4
    bonus = 2 * t + 3 * max(0, gain - b2_ceil)
    assert bonus <= h0
    return h0 - bonus


def fixed_jet_level(t: int, ell: int, core: int, h_val: int, r_val: int,
                    j: int, b: int, s_deg: int, a_ord: int) -> int | None:
    m_dim = (s_deg + 2) * (s_deg + 1) // 2
    c_a = (a_ord + 2) * (a_ord + 1) * a_ord // 6
    e_s = s_deg * (s_deg + 1) * (s_deg + 2) // 3
    best = None
    for p in range(min(j, s_deg + 1) + 1):
        q_max = 1 if p == 0 else min(a_ord + 1, (s_deg + 1) // p)
        for q in range(1, q_max + 1):
            p_rows = p * q * (q + 1) // 2
            if p_rows >= m_dim:
                continue
            v_ord = p * q * (q - 1) * (q + 1) // 3
            lhs = a_ord * m_dim * t
            rhs = c_a * N + e_s * D + a_ord * p_rows * ell + v_ord * (core - D)
            if rhs >= lhs:
                continue
            gap = lhs - rhs
            pr = 4 * b - 2 + 2 * s_deg * b + ceil_div((m_dim - p_rows) * (a_ord * r_val + s_deg * h_val), gap)
            if best is None or pr < best:
                best = pr
    return best


@dataclass(frozen=True)
class Window:
    name: str
    errors: int
    cutoff: int
    lin_mult: int
    r1: int
    u1: int
    s1s: tuple[int, ...]
    r2: int
    u2: int
    s2s: tuple[int, ...]
    mode: str
    res4_bound: int
    ord_bound: int
    alphas4: tuple[int, ...]
    betas4: tuple[int, ...]
    alphas_other: tuple[int, ...]
    betas_other: tuple[int, ...]


WINDOWS = (
    Window(
        "W0 (671,088,639)", 671088639, 1000, 17,
        6, 1, (229, 195, 166, 142, 123),
        11, 2, (127, 113, 100, 90, 82),
        "W0", 110297, 2125224324,
        (170, 297, 447, 614, 740, 862, 944, 972, 1064, 1085, 1171, 1194, 1171),
        (528, 401, 431, 429, 497, 492, 630, 929, 845, 1111, 868, 770, 943),
        (2032, 1792, 1457, 1373, 0, 981, 958, 785, 722, 604, 406, 372, 237, 202, 133, 123, 0, 0, 0),
        (2286, 1941, 2300, 1212, 0, 1296, 420, 790, 429, 539, 1501, 1168, 1850, 1431, 1584, 639, 2975, 0, 0),
    ),
    Window(
        "W1 (671,088,640)", 671088640, 1000, 17,
        6, 1, (229, 195, 166, 142, 123),
        11, 2, (127, 113, 100, 90, 82),
        "W1", 110297, 2125224327,
        (170, 297, 447, 614, 740, 862, 944, 972, 1064, 1085, 1171, 1194, 1171),
        (528, 401, 431, 429, 497, 492, 630, 929, 845, 1111, 868, 770, 943),
        (2032, 1792, 1457, 1373, 0, 981, 958, 785, 722, 604, 406, 290, 237, 202, 133, 123, 0, 0, 0),
        (2286, 1941, 2300, 1212, 0, 1296, 420, 790, 429, 539, 1501, 1918, 1850, 1431, 1584, 639, 2975, 0, 0),
    ),
    Window(
        "W2 (678,017,000)", 678017000, 4000, 18,
        8, 1, (724, 639, 564, 499, 444),
        15, 2, (247, 226, 207, 191, 178),
        "W2", 429567, 2147483404,
        (214, 313, 472, 655, 862, 1078, 1265, 1405, 1601, 1717, 1781, 1948, 2016, 2129, 2229, 2253, 2292, 1948),
        (709, 610, 483, 563, 644, 708, 735, 915, 756, 882, 1632, 937, 1437, 1187, 809, 932, 861, 4272),
        (3076, 3139, 2783, 2096, 0, 1845, 1760, 1669, 1601, 1404, 1200, 923, 993, 673, 639, 476, 446, 315, 321, 249, 182, 0, 0, 0),
        (7904, 3164, 3036, 6112, 0, 3363, 2288, 1422, 290, 692, 1376, 3306, 340, 3549, 2240, 3507, 2158, 3685, 984, 544, 481, 14490, 0, 0),
    ),
    Window(
        "W3 (679,477,247)", 679477247, 5000, 18,
        9, 1, (753, 673, 602, 539, 484),
        17, 2, (297, 273, 253, 234, 219),
        "W3", 673895, 2136173818,
        (260, 317, 475, 663, 873, 1107, 1331, 1504, 1744, 1892, 2120, 2180, 2368, 2445, 2585, 2726, 2821, 2879, 2901, 2963, 2585),
        (731, 674, 525, 580, 658, 744, 909, 1339, 945, 1100, 900, 1736, 1074, 1898, 1616, 1211, 974, 969, 1216, 887, 4838),
        (4236, 3583, 3295, 2985, 0, 2638, 2494, 2331, 1864, 1897, 1625, 1517, 1171, 1204, 955, 962, 815, 633, 484, 446, 319, 320, 225, 222, 0, 0, 0),
        (5049, 7371, 5935, 4680, 0, 1744, 1085, 614, 3667, 1070, 2343, 1583, 4416, 1680, 3553, 1040, 1449, 2907, 4100, 2652, 4297, 1132, 1709, 468, 21890, 0, 0),
    ),
)


def collinear_mass(w: Window, j: int) -> int:
    if j == 0:
        return 0
    if j <= 2:
        return j * (w.errors + 1)
    core = (N - w.errors) - (w.errors // w.cutoff + 1)
    u = ceil_div(j * core * core, core + (j - 1) * D)
    return min(j * (w.errors + 1), j * N - (j - 1) * u)


def ord_head_mass(w: Window, j: int) -> int:
    if j <= 3:
        return j * (w.errors + 1)
    if j == 4:
        base = collinear_mass(w, 4)
        if w.mode == "W0":
            return max(base, 2125114027)
        if w.mode in ("W1", "W2"):
            return max(base, 3 * (w.errors + 1) + (1 + w.errors // 6))
        return max(base, 3 * (w.errors + 1) + (1 + w.errors // 7))
    if j == 5:
        base = collinear_mass(w, 5)
        if w.mode in ("W0", "W1"):
            return max(base, 2058021547)
        return base
    return collinear_mass(w, j)


def verify_window(w: Window) -> int:
    t = N - w.errors
    ell = w.errors // w.cutoff + 1
    core = t - ell
    assert 5 * t > N + 6 * D
    assert 4 * N <= (t - D) * (w.lin_mult - 1)
    assert 15 * core > 3 * N + 20 * D and 13 * core > 3 * N + 13 * D
    assert w.ord_bound < BUDGET

    # Check all 10 conditioned surfaces (primary + companion, h = 0..4)
    w1s, v1s, w2s, v2s = [], [], [], []
    for h in range(5):
        for comp, r, u_base, s_tuple, ws, vs in (
            (False, w.r1, w.u1, w.s1s, w1s, v1s),
            (True, w.r2, w.u2, w.s2s, w2s, v2s),
        ):
            u = 0 if h == 0 else u_base
            s = s_tuple[h]
            wt = r * t - h * u * D
            v = (wt - 1) // D
            assert u * h <= r <= s + 1 and wt > 0 and s + h <= w.cutoff
            sav = row_count(s, r) - row_count(s, r - u)
            pc = u * u * (s + 1)
            for m in range(h + 1):
                assert row_count(s, r - u * m) + m * sav <= row_count(s, r) + comb(m, 2) * pc
            assert N * row_count(s, r) + comb(h, 2) * D * pc < col_count(s, v, wt) + h * core * sav
            assert 2 * wt * v < P2 and s * (s - 1) < P2
            ws.append(wt)
            vs.append(v)

    total_m_checks = 0
    max_tot = 0
    max_res4 = 0
    for j in range(v1s[0] + 1):
        h = min(j, 4)
        rem = j - h
        u1h = 0 if h == 0 else w.u1
        s1, v1 = w.s1s[h] - rem, v1s[h] - rem
        s2, v2 = w.s2s[h] - rem, v2s[h] - rem
        assert 0 <= s2 <= s1 and 0 <= v1 <= v2
        d_star = v1s[h] * (N - D) + h * u1h * (t - 1 - D) - (w.r1 * w.errors + 1 + rem * (w.errors + 1))
        assert d_star >= 0
        hm = ord_head_mass(w, j)
        empty = s1 + s1 * v2 + v1 * (s2 + w.cutoff) + w.lin_mult * s2
        max_tot = max(max_tot, hm + empty)
        if j == 4:
            max_res4 = max(max_res4, empty)
        fallback = s2 + v2

        # Exhaustive (b, m) check for EVERY integer b in [2..v1] and EVERY integer m in [b..s2]
        for b in range(2, v1 + 1):
            w_max = min(w1s[h] - rem * D - 1, b * t - 1)
            assert b * D <= w_max
            h_val = blowup_h_core(b, w_max, t, w.errors, d_star)
            r_val = (2 * b - 1) * N
            conic = max(fallback, 4 * b - 2 + 2 + ceil_div(5 * (r_val + 2 * h_val), 5 * t - N - 6 * D))
            tier_vals = []
            cur = None
            for s_deg, a_ord in LEVELS:
                pr = fixed_jet_level(t, ell, core, h_val, r_val, j, b, s_deg, a_ord)
                if pr is not None:
                    cur = pr if cur is None else min(cur, pr)
                assert cur is not None
                tier_vals.append((s_deg * (s_deg - 1), max(fallback, cur)))
            for m in range(b, s2 + 1):
                if b == 2 and m == 2:
                    up = conic
                else:
                    up = min(val for thr, val in tier_vals if thr < m)
                for c in range(b, v1 + 1):
                    a = w.alphas4[c - 2] if j == 4 else w.alphas_other[j]
                    bt = w.betas4[c - 2] if j == 4 else w.betas_other[j]
                    assert up * m <= a * m + bt * b
                total_m_checks += 1

        for c in range(2, v1 + 1):
            a = w.alphas4[c - 2] if j == 4 else w.alphas_other[j]
            bt = w.betas4[c - 2] if j == 4 else w.betas_other[j]
            u_rem = v1 - c
            d_rem = v2 - c
            if u_rem == 0:
                extra = 0
            elif u_rem == 1:
                assert w.lin_mult <= a
                extra = max(w.cutoff, w.lin_mult * (s1 - s2))
            else:
                assert d_rem + u_rem + w.lin_mult <= a
                extra = u_rem * w.cutoff + max(0, (s1 - s2 + d_rem + u_rem + w.lin_mult - a) * d_rem)
            res = s1 + s2 * a + v1 * bt + extra
            max_tot = max(max_tot, hm + res)
            if j == 4:
                max_res4 = max(max_res4, res)

    assert max_res4 == w.res4_bound, f"{w.name}: res4 {max_res4} != {w.res4_bound}"
    assert max_tot == w.ord_bound, f"{w.name}: max_tot {max_tot} != {w.ord_bound}"
    print(f"[PASS] {w.name:18s} res4={max_res4:9,d}  max_tot={max_tot:13,d}  slack={BUDGET - max_tot:+11,d}  (j,b,m) checks={total_m_checks:,}")
    return total_m_checks


def main() -> None:
    total = sum(verify_window(w) for w in WINDOWS)
    # Verify core_sharpened_floors at 671,088,640 with res4 = 110,297
    res = 110297
    min_heads = BUDGET + 1 - res
    min_b = ceil_div(min_heads - 3 * (N - 4 * D), 2)
    assert min_b == 268380302 and 2 * D - min_b == 55152
    max_coll = 3 * (671088640 + 1) + (1 + 671088640 // 5) - min_heads
    assert max_coll == 110300
    min_img = ceil_div(2 * min_heads + 3 * (12 * K_DIM - 8) - 6 * N - 72, 4)
    assert min_img == 671033468
    assert 2 * min_img - N == 268325112
    assert N - min_img == 402708356
    print(f"ALL CORE-MULTIPLICITY CHECKS PASSED ({total:,} exact (j,b,m) dual inequalities; B >= {min_b:,}, coll <= {max_coll:,}, |h(H_reg)| >= {min_img:,})")


if __name__ == "__main__":
    main()
