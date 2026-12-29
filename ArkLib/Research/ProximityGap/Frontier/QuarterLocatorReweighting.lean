/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Quarter-Rate Witnesses with Fewer Locator Modes

Exact union-identity, allocation, and exclusivity arithmetic from
`quarter-locator-reweighting.md` at `n = 2^30`, `h = n / 64`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterLocatorReweighting

/-- Values of `j - j * (j - 1) / 2` for `j = 0, 1, 2, 3, 4` are
`0, 1, 1, 0, -2`, explaining `U = W - P + N_3 + 3 * N_4`. -/
theorem inclusion_exclusion_four_anchors :
    (0 : ℤ) - 0 * (0 - 1) / 2 = 0 ∧
      (1 : ℤ) - 1 * (1 - 1) / 2 = 1 ∧
      (2 : ℤ) - 2 * (2 - 1) / 2 = 1 ∧
      (3 : ℤ) - 3 * (3 - 1) / 2 = 0 ∧
      (4 : ℤ) - 4 * (4 - 1) / 2 = -2 := by
  norm_num

/-- Exact selected union sizes and margins over `2^30` and `2^31` for both
named fields, recovering `38987` and `74433` words over the pair bounds. -/
theorem exact_union_and_margins :
    let w1 := (1088872068 : ℕ)
    let p1 := 14893542
    let extra1 := 15484 + 15484 + 3 * 2673
    let w2 := (2166222587 : ℕ)
    let p2 := 18582533
    let extra2 := 22992 + 22986 + 3 * 9485
    extra1 = 38987 ∧
      w1 - p1 + extra1 = 1074017513 ∧
      1074017513 - 2 ^ 30 = 275689 ∧
      extra2 = 74433 ∧
      w2 - p2 + extra2 = 2147714487 ∧
      2147714487 - 2 ^ 31 = 230839 := by
  norm_num

/-- Allocation optimality `g = floor((3 * h + 1) / K)` and resulting error
ceilings `n - 18 * h + 1 - g` for both named fields. -/
theorem optimal_gains_and_ceilings :
    let n := (2 : ℕ) ^ 30
    let h := n / 64
    (3 * h + 1) / 2162 = 23280 ∧
      n - 18 * h + 1 - 23280 = 771728657 ∧
      (3 * h + 1) / 4769 = 10553 ∧
      n - 18 * h + 1 - 10553 = 771741384 := by
  norm_num

/-- Both new ceilings strictly improve the earlier rotated-locator ceilings. -/
theorem strictly_improves_earlier_ceilings :
    (771728657 : ℕ) < 771728668 ∧ 771741384 < 771741388 := by
  norm_num

/-- Minimum exclusive-mode lower bounds strictly exceed the corresponding
over-budget margins `U - budget`, guaranteeing every budget-exceeding
subfamily hits every selected mode. -/
theorem exclusive_bounds_exceed_margins :
    (275689 : ℕ) < 411198 ∧ (230839 : ℕ) < 389462 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterLocatorReweighting
