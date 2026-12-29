/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Counting Locator Lists Across Rotated Anchors

Exact inclusion-exclusion, degree, allocation, and ceiling checks from
`rotated-locator-union.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.RotatedLocatorUnion

/-- Bonferroni / inclusion-exclusion inequality: for every integer `z >= 1`,
`z - z * (z - 1) / 2 <= 1`, expressed in `ℤ` as `2 * z - z * (z - 1) <= 2`. -/
theorem singles_minus_pairs_le_one (z : ℤ) :
    2 * z - z * (z - 1) ≤ 2 := by
  nlinarith [sq_nonneg (z - 1)]

/-- All four rows satisfy `singles - pairs > budget` with exact differences. -/
theorem union_beats_budget_all_four_rows :
    1090462734 - 16704778 = (1073757956 : ℕ) ∧ (2 : ℕ) ^ 30 < 1073757956 ∧
      2167292585 - 19647448 = (2147645137 : ℕ) ∧ (2 : ℕ) ^ 31 < 2147645137 ∧
      1092217628 - 310704 = (1091906924 : ℕ) ∧ (2 : ℕ) ^ 30 < 1091906924 ∧
      2151345320 - 1729758 = (2149615562 : ℕ) ∧ (2 : ℕ) ^ 31 < 2149615562 := by
  norm_num

/-- All four new error ceilings strictly improve the previous ceilings. -/
theorem new_ceilings_strictly_improve :
    (771728668 : ℕ) < 771730931 ∧
      771741388 < 771742624 ∧
      921069160 < 921278875 ∧
      921883348 < 922039409 := by
  norm_num

/-- Allocation capacity check `K * g + h - 1 <= R * h` for all four rows
(`R = 4, M = 64` at quarter rate; `R = 8, M = 128` at eighth rate). -/
theorem allocation_capacity_all_four_rows :
    let h4 := (2 : ℕ) ^ 30 / 64
    let h8 := (2 : ℕ) ^ 30 / 128
    2163 * 23269 + h4 - 1 ≤ 4 * h4 ∧
      4771 * 10549 + h4 - 1 ≤ 4 * h4 ∧
      34 * 1677721 + h8 - 1 ≤ 8 * h8 ∧
      68 * 863533 + h8 - 1 ≤ 8 * h8 := by
  norm_num

/-- Message degree bound: for `n = M * h`, `k = 16 * h`, `(h - 1) + 15 * h = k - 1`. -/
theorem message_degree_eq_k_sub_one {h : ℕ} (hh : 1 ≤ h) :
    (h - 1) + 15 * h = 16 * h - 1 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.RotatedLocatorUnion
