/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Quarter- and Eighth-Rate Safety from a Common Component

Exact threshold, budget, and degree-weighted Jacobian cost identities from
`quarter-eighth-shared-component-safety.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterEighthSharedComponentSafety

/-- First construction safe errors plus agreements equal `n = 2^30`, and
both maximum bad-label counts are strictly below `2 * n = 2^31`. -/
theorem first_construction_bounds :
    let n : ℕ := 2 ^ 30
    498522978 + 575218846 = n ∧
      (2139423135 : ℕ) < 2 * n ∧
      656175518 + 417566306 = n ∧
      (2144204508 : ℕ) < 2 * n := by
  norm_num

/-- Degree-weighted Jacobian construction strictly improves both first
failures and stays strictly below `2 * n = 2^31`. -/
theorem weighted_jacobian_improvements :
    let n : ℕ := 2 ^ 30
    (498522979 : ℕ) < 503316474 ∧
      (656175519 : ℕ) < 662710816 ∧
      (2137705552 : ℕ) < 2 * n ∧
      (2147480528 : ℕ) < 2 * n := by
  norm_num

/-- Algebraic difference in the degree-weighted Jacobian cost formula:
with `N_0 = (v + 1) * L`, `N_f = (v - b + 1) * (L - W)`, and
`N_G = b * a * D` where `L = a * (D + W)`, we have
`N_0 - N_f - N_G = b * a * W + (v - b + 1) * W`. -/
theorem jacobian_residual_columns (v b a D W : ℤ) :
    let L := a * (D + W)
    let N0 := (v + 1) * L
    let Nf := (v - b + 1) * (L - W)
    let NG := b * a * D
    N0 - Nf - NG = b * a * W + (v - b + 1) * W := by
  dsimp
  ring

/-- Four-head collinearity test `4 * (t - 511) > n + 4 * d` holds at both
rates `1/4` (`t = 575218846`) and `1/8` (`t = 417566306`). -/
theorem four_large_heads_collinear_test :
    let n : ℕ := 2 ^ 30
    n + 4 * (n / 4 - 1) < 4 * (575218846 - 511) ∧
      n + 4 * (n / 8 - 1) < 4 * (417566306 - 511) := by
  norm_num

/-- Residual resultant degree bound `E_c = (b0 - c) * (m - c) + (b1 - c) * (h - c)`
vanishes when `c = b0` and `c = b1`. -/
theorem resultant_degree_zero_when_full (b0 b1 h m : ℤ) :
    (b0 - b0) * (m - b0) + (b1 - b1) * (h - b1) = 0 := by
  ring

end ArkLib.Research.ProximityGap.Frontier.QuarterEighthSharedComponentSafety
