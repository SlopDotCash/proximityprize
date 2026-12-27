/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyRatioRankObstruction

Standalone exponent and operator-norm algebraic checks from `paley-ratio-rank-obstruction.md`.
All statements are proved directly over `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRatioRankObstruction

/-- Sparse five-site exponent regime: for `N = p^a`, `M = p^b`, `W = N^4 * M <= p^(2 - eps)`,
with `a = b`, `5 * a <= 2 - eps` gives `a <= 2 / 5 - eps / 5`. -/
theorem one_set_exponent_cap (a eps : ℚ) (h : 5 * a ≤ 2 - eps) :
    a ≤ 2 / 5 - eps / 5 := by
  linarith

/-- Three-set sharp exponent check at `M = p^(1/2)`:
`W = N^4 * M <= p^(2 - eps)` gives `N <= p^(3/8 - eps/4)`. -/
theorem three_set_exponent_cap (a eps : ℚ) (h : 4 * a + 1 / 2 ≤ 2 - eps) :
    a ≤ 3 / 8 - eps / 4 := by
  linarith

/-- Rank lower-bound squaring step: from `c^2 <= T^2 * k * F^2`,
`0 <= T^2 * k * F^2 - c^2`. -/
theorem rank_lower_bound_squared (c T k F : ℚ)
    (h : c ^ 2 ≤ T ^ 2 * k * F ^ 2) :
    0 ≤ T ^ 2 * k * F ^ 2 - c ^ 2 := by
  linarith

/-- Fourth-trace operator bound: `2 / N` bounds repeated-index contribution, and for `N >= 2`,
`2 / N <= 1`. -/
theorem fourth_trace_repeated_index (N : ℚ) (hN : 2 ≤ N) :
    2 / N ≤ 1 := by
  have hpos : 0 < N := by linarith
  rw [div_le_one hpos]
  exact hN

/-- Full-field scaling exponent check: `N <= p^(1/4 - eps)` implies `N^4 / p <= p^(-4 * eps)`. -/
theorem full_field_scaling_exponent (a eps : ℚ) (h : a ≤ 1 / 4 - eps) :
    4 * a - 1 ≤ -4 * eps := by
  linarith

/-- Log-exponent gap between exact real rank (`7`) and total-variation mixture bound (`9`),
and between full-field real rank (`8`) and mixture bound (`10`). -/
theorem log_exponent_gaps :
    9 - 7 = 2 ∧ 10 - 8 = 2 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyRatioRankObstruction
