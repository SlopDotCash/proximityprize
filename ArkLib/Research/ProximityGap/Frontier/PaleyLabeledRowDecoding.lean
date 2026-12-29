/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Classical Paley Discrepancy and Ordinary Binary List Decoding

Core transfer inequalities and production subgroup list-size ceilings from
`paley-labeled-row-decoding.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyLabeledRowDecoding

/-- Production subgroup list-size bounds at `u = 2^30`,
`r = floor(12 * u / 25) = 515396075`, `t = u - 2 * r = 42949674`:
using `Lambda_1 = 197063` and `Lambda_2 = 146018`, the worst-center list
sizes are at most `22604` and `12410`. -/
theorem production_subgroup_list_caps :
    let u : ℕ := 2 ^ 30
    let r : ℕ := (12 * u) / 25
    let t : ℕ := u - 2 * r
    r = 515396075 ∧
      t = 42949674 ∧
      (197063 ^ 2 * u) / (t - 1) ^ 2 = 22604 ∧
      (146018 ^ 2 * u) / (t - 1) ^ 2 = 12410 := by
  norm_num

/-- Finite transfer from list decoding to rectangle discrepancy:
if `|S(A, B)| <= (t + d + 1) * m + a * L` and `a, m > 0`, dividing by
`a * m` gives `|S(A, B)| / (a * m) <= (t + d + 1) / a + L / m`. -/
theorem rectangle_from_list_bound {S t d m a L : ℝ}
    (ha : 0 < a) (hm : 0 < m)
    (h : |S| ≤ (t + d + 1) * m + a * L) :
    |S| / (a * m) ≤ (t + d + 1) / a + L / m := by
  have hpos : 0 < a * m := mul_pos ha hm
  calc
    |S| / (a * m) ≤ ((t + d + 1) * m + a * L) / (a * m) :=
      div_le_div_of_nonneg_right h (le_of_lt hpos)
    _ = (t + d + 1) / a + L / m := by field_simp

/-- Unconditional two-point orthogonality list bound: if
`L * (t - 1)^2 <= p * u` and `t > 1`, then `L <= p * u / (t - 1)^2`. -/
theorem unconditional_l2_list_bound {L t p u : ℝ}
    (ht : 1 < t) (h : L * (t - 1) ^ 2 ≤ p * u) :
    L ≤ p * u / (t - 1) ^ 2 := by
  have hden : 0 < (t - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact (le_div_iff₀ hden).mpr h

/-- Fraction bound in the separating-set greedy step: for odd `p >= 3`,
`(p + 1) / (2 * p) <= 2 / 3`. -/
theorem separating_fraction_le_two_thirds {p : ℚ} (hp : 3 ≤ p) :
    (p + 1) / (2 * p) ≤ 2 / 3 := by
  have hpos : 0 < 2 * p := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- Center-split bound: if `(t - 1) * B <= |S_pos| + |S_neg|` and
`t > 1`, dividing by `t - 1` bounds `B`. -/
theorem center_split_list_bound {t B Spos Sneg : ℝ}
    (ht : 1 < t) (h : (t - 1) * B ≤ Spos + Sneg) :
    B ≤ (Spos + Sneg) / (t - 1) := by
  have hpos : 0 < t - 1 := by linarith
  exact (le_div_iff₀' hpos).mpr h

end ArkLib.Research.ProximityGap.Frontier.PaleyLabeledRowDecoding
