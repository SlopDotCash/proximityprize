/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Exact First-Prime Quarter-Rate Three-Head Threshold

Exact root-score, unused-site, and bracket arithmetic from
`quarter-three-head-root-score.md` at `n = 2^30`, `D = n / 4 - 2 = 268435454`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterThreeHeadRootScore

/-- Unused-site and population identity: setting
`h = n - 3 * (t - 1) + 2 * r + x`, we have
`3 * n - 6 * (t - 1) + 2 * x + 3 * r = n - r + 2 * h`. -/
theorem population_equals_n_sub_r_add_two_h (n t r x : ℤ) :
    let h := n - 3 * (t - 1) + 2 * r + x
    3 * n - 6 * (t - 1) + 2 * x + 3 * r = n - r + 2 * h := by
  dsimp
  ring

/-- Known bounds on the root-score maximum `S`:
`3 * (3 * n / 16) = 603979776` and `3 * D = 805306362`, giving
`E_3 = 1 + floor((3489660928 - S) / 6)` in `[447392428, 480946859]`. -/
theorem root_score_bracket_endpoints :
    let n := (2 : ℕ) ^ 30
    let D := n / 4 - 2
    3 * (3 * n / 16) = 603979776 ∧
      3 * D = 805306362 ∧
      1 + (3489660928 - 805306362) / 6 = 447392428 ∧
      1 + (3489660928 - 603979776) / 6 = 480946859 := by
  norm_num

/-- Cutoff equivalence: `E_3 <= 469762048` iff `S >= 671088641`. -/
theorem cutoff_iff_score {S : ℕ} (hS : S ≤ 805306362) :
    1 + (3489660928 - S) / 6 ≤ 469762048 ↔ 671088641 ≤ S := by
  omega

/-- Impossibility of `S = 3 * D - 1`: at degree `m = D`, `2 * k - 3 * D` is
congruent to `D` modulo `2`, which is even (`D = 268435454`), while
`3 * D - 1` is odd. -/
theorem cannot_attain_three_D_sub_one (k : ℕ) :
    2 * k ≠ 3 * 268435454 + 3 * 268435454 - 1 := by
  omega

/-- Quotient score comparison on the order-64 prefix family:
`2 * (15 + 15 + 4) - 3 * 15 = 23 < 36`. -/
theorem prefix_family_below_cubic :
    2 * (15 + 15 + 4) - 3 * (15 : ℕ) = 23 ∧ (23 : ℕ) < 36 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterThreeHeadRootScore
