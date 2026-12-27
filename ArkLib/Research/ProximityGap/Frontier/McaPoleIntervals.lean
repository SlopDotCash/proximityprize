/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate MCA failure as the field size varies (`mca-pole-intervals.md`)

Standalone Mathlib-only formalization of the counting inequalities, slope monotonicity from
`B = 2^126`, step-count bound `2 * s * g ≤ 2^22`, and quoted table checks from
`docs/research/proximity-gap/mca-pole-intervals.md`:

1. **`pole_interval_step_and_slope`:** for any `g M_g : ℕ`, setting `s = 2 ^ 21 / g` and
   `d = 1 + 64 * M_g / 2 ^ 128`, proves:
   - `2 * s * g ≤ 2 ^ 22`,
   - `64 * M_g < d * 2 ^ 128` (strict slope advantage of the right affine function of `B`).
2. **`pole_interval_mask_counting`:** for `M_g q B : ℕ` with `d = 1 + 64 * M_g / 2 ^ 128`,
   `K = B + d`, `d ≤ M_g`, `q < (M_g - d + 1) * 2 ^ 128`, `B = q / 2 ^ 128`, `2 ^ 126 ≤ B`,
   and the base check `64 * M_g * (2 ^ 126 + d - 1) < d * (2 ^ 128 * 2 ^ 126 - 256)`, proves:
   - `K ≤ M_g`,
   - `128 * Nat.choose K 2 ≤ 64 * M_g * (B + d - 1)`,
   - `64 * M_g * (B + d - 1) < d * (2 ^ 128 * B - 256)`,
   - `128 * Nat.choose K 2 < d * (q - 256)`.
3. **`pole_interval_table_checks`:** verifies on the 8 quoted table rows
   `(ratio_1e5, g, err)` with `ratio_1e5` in `{100000, 97259, 62930, 49801, 44965, 35631, 28540,
   25033}`, `g` in `{20, 21, 40, 60, 70, 100, 140, 178}`, and `err` in `{520093677, 520093676,
   520093657, 520093637, 520093627, 520093597, 520093557, 520093519}` that:
   - `178 - 20 + 1 = 159`, `20 ≤ 38`, `38 < 142`, `142 ≤ 178`,
   - every row satisfies `20 ≤ g ≤ 178`, `25000 ≤ ratio_1e5 ≤ 100000`, `err = 520093697 - g`,
   - consecutive rows have strictly decreasing `ratio_1e5`, strictly increasing `g`, and strictly
     decreasing `err`,
   - and `2 * (2 ^ 21 / g) * g ≤ 2 ^ 22` holds for each row's `g`.

This file does NOT formalize the `(7,7)` / `(7,8)` signed pattern DP producing `M_g` and `Q_g`,
the dominance switches at `g = 38` and `g = 142`, the cited construction supplying `> B` bad labels
at `520093697 - g` errors, or `scripts/probes/probe_mca_pole_intervals.py`. The 8 table cutoff
values are quoted literals checked only for consistency and monotonicity.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaPoleIntervals

/-! ### 1. Step-count bound and strict slope advantage -/

theorem pole_interval_step_and_slope (g M_g : ℕ) :
    let s : ℕ := 2 ^ 21 / g
    let d : ℕ := 1 + 64 * M_g / 2 ^ 128
    2 * s * g ≤ 2 ^ 22 ∧ 64 * M_g < d * 2 ^ 128 := by
  dsimp only
  constructor
  · have hmul : (2 ^ 21 / g) * g ≤ 2 ^ 21 := Nat.div_mul_le_self (2 ^ 21) g
    calc 2 * (2 ^ 21 / g) * g = 2 * ((2 ^ 21 / g) * g) := by ring
      _ ≤ 2 * 2 ^ 21 := Nat.mul_le_mul_left 2 hmul
      _ = 2 ^ 22 := by norm_num
  · have hpos : (0 : ℕ) < 2 ^ 128 := by positivity
    have hlt : 64 * M_g < 64 * M_g / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 :=
      Nat.lt_div_mul_add hpos (a := 64 * M_g)
    have hcomm : (1 + 64 * M_g / 2 ^ 128) * 2 ^ 128 =
        64 * M_g / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 := by ring
    rw [hcomm]
    exact hlt

/-! ### 2. Counting inequality from `B = 2^126` -/

theorem pole_interval_mask_counting (M_g q B : ℕ)
    (hB : B = q / 2 ^ 128)
    (hB0 : 2 ^ 126 ≤ B)
    (hdM : 1 + 64 * M_g / 2 ^ 128 ≤ M_g)
    (hq : q < (M_g - (1 + 64 * M_g / 2 ^ 128) + 1) * 2 ^ 128)
    (hbase : 64 * M_g * (2 ^ 126 + (1 + 64 * M_g / 2 ^ 128) - 1) <
      (1 + 64 * M_g / 2 ^ 128) * (2 ^ 128 * 2 ^ 126 - 256)) :
    let d : ℕ := 1 + 64 * M_g / 2 ^ 128
    let K : ℕ := B + d
    K ≤ M_g ∧
    128 * Nat.choose K 2 ≤ 64 * M_g * (B + d - 1) ∧
    64 * M_g * (B + d - 1) < d * (2 ^ 128 * B - 256) ∧
    128 * Nat.choose K 2 < d * (q - 256) := by
  dsimp only
  set d : ℕ := 1 + 64 * M_g / 2 ^ 128
  set K : ℕ := B + d
  have hpos : (0 : ℕ) < 2 ^ 128 := by positivity
  have hKM : K ≤ M_g := by
    have hqdiv : q / 2 ^ 128 < M_g - d + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hq
    omega
  have hpair : 128 * Nat.choose K 2 ≤ 64 * M_g * (B + d - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ K * (K - 1) := Nat.even_mul_pred_self K |>.two_dvd
    have hcancel : 128 * (K * (K - 1) / 2) = 64 * (K * (K - 1)) := by
      rcases heven with ⟨c, hc⟩
      rw [hc, Nat.mul_div_cancel_left c (by norm_num : 0 < 2)]
      ring
    rw [hcancel]
    have h1 : 64 * (K * (K - 1)) = 64 * K * (K - 1) := by ring
    rw [h1]
    have h2 : 64 * K ≤ 64 * M_g := Nat.mul_le_mul_left 64 hKM
    have h3 : K - 1 = B + d - 1 := rfl
    rw [h3]
    exact Nat.mul_le_mul_right (B + d - 1) h2
  have hslope : 64 * M_g < d * 2 ^ 128 := (pole_interval_step_and_slope 1 M_g).2
  have hstep : 64 * M_g * (B + d - 1) < d * (2 ^ 128 * B - 256) := by
    set Δ : ℕ := B - 2 ^ 126
    have hBsplit : B = 2 ^ 126 + Δ := by omega
    have h256 : 256 ≤ 2 ^ 128 * 2 ^ 126 := by norm_num
    have hlinL : 64 * M_g * (B + d - 1) =
        64 * M_g * (2 ^ 126 + d - 1) + 64 * M_g * Δ := by
      have : B + d - 1 = (2 ^ 126 + d - 1) + Δ := by omega
      rw [this, mul_add]
    have hlinR : d * (2 ^ 128 * B - 256) =
        d * (2 ^ 128 * 2 ^ 126 - 256) + (d * 2 ^ 128) * Δ := by
      have : 2 ^ 128 * B - 256 = (2 ^ 128 * 2 ^ 126 - 256) + 2 ^ 128 * Δ := by
        rw [hBsplit, mul_add, ← Nat.sub_add_comm h256]
      rw [this, mul_add]
      ring
    rw [hlinL, hlinR]
    have hΔ : 64 * M_g * Δ ≤ (d * 2 ^ 128) * Δ := Nat.mul_le_mul_right Δ hslope.le
    exact Nat.add_lt_add_of_lt_of_le hbase hΔ
  have hqlo : 2 ^ 128 * B ≤ q := by
    rw [hB, mul_comm]
    exact Nat.div_mul_le_self q (2 ^ 128)
  have hfinal : 128 * Nat.choose K 2 < d * (q - 256) := by
    have hsub : 2 ^ 128 * B - 256 ≤ q - 256 := Nat.sub_le_sub_right hqlo 256
    have hmul : d * (2 ^ 128 * B - 256) ≤ d * (q - 256) := Nat.mul_le_mul_left d hsub
    exact lt_of_le_of_lt hpair (lt_of_lt_of_le hstep hmul)
  exact ⟨hKM, hpair, hstep, hfinal⟩

/-! ### 3. Quoted table checks (8 sufficient field ranges) -/

private def tableRows : List (ℕ × ℕ × ℕ) :=
  [ (100000, 20, 520093677)
  , (97259, 21, 520093676)
  , (62930, 40, 520093657)
  , (49801, 60, 520093637)
  , (44965, 70, 520093627)
  , (35631, 100, 520093597)
  , (28540, 140, 520093557)
  , (25033, 178, 520093519) ]

private def rowsValid (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  rs.all fun r =>
    20 ≤ r.2.1 && r.2.1 ≤ 178 &&
    25000 ≤ r.1 && r.1 ≤ 100000 &&
    r.2.2 == 520093697 - r.2.1 &&
    2 * (2 ^ 21 / r.2.1) * r.2.1 ≤ 2 ^ 22

private def rowsMono : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    (b.1 < a.1) && (a.2.1 < b.2.1) && (b.2.2 < a.2.2) && rowsMono (b :: rest)

theorem pole_interval_table_checks :
    178 - 20 + 1 = 159 ∧
    20 ≤ 38 ∧ 38 < 142 ∧ 142 ≤ 178 ∧
    tableRows.length = 8 ∧
    rowsValid tableRows = true ∧
    rowsMono tableRows = true := by
  decide

end ArkLib.Research.ProximityGap.Frontier.McaPoleIntervals
