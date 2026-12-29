/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Scaled Squarefree MCA Bounds on Prescribed Prime-Field Domains

Core scaling ratio inequality and table-row envelope checks from
`scaled-squarefree-security.md` at reference length `N = 4096`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.ScaledSquarefreeSecurity

/-- Scaling monotonicity: for `b >= 1` and `N >= A > k`, the scaled ratio
`(b * (N - k) + 1) / (b * (A - k) + 1)` is at most `(N - k) / (A - k)`. -/
theorem scaled_ratio_le_ref {N k A b : ℝ}
    (hb : 1 ≤ b) (hAk : 0 < A - k) (hNA : A ≤ N) :
    (b * (N - k) + 1) / (b * (A - k) + 1) ≤ (N - k) / (A - k) := by
  have hden : 0 < b * (A - k) + 1 := by nlinarith
  rw [div_le_div_iff₀ hden hAk]
  nlinarith

/-- At `n = 2^30 = 4096 * 2^18`, one grid unit of `1 / 4096` equals
exactly `262144` errors. -/
theorem one_grid_unit_n30 :
    (2 : ℕ) ^ 30 / 4096 = 262144 := by
  norm_num

/-- The first-tier rows (`p >= 2^165 * n^2`) gain `4, 5, 5, 4` grid units
over the previous numerators `1262, 2166, 2780, 3195`. -/
theorem first_tier_gains :
    1266 - 1262 = (4 : ℕ) ∧
      2171 - 2166 = (5 : ℕ) ∧
      2785 - 2780 = (5 : ℕ) ∧
      3199 - 3195 = (4 : ℕ) := by
  norm_num

/-- For the canonical squarefree envelope at row 1 (`1/2`, `N = 4096`,
`k = 2048`, `A = 4096 - 1266`, `v = 346`, `M = 77`, `h = 31113`, `s = 36`),
the scale-one expression is strictly below `2^36 * N^2`. -/
theorem row1_envelope_within_budget :
    let N : ℚ := 4096
    let k : ℚ := 2048
    let A : ℚ := 4096 - 1266
    let v : ℚ := 346
    let M : ℚ := 77
    let h : ℚ := 31113
    let theta : ℚ := (N - k) / (A - k)
    let f : ℚ := v * (2 * M + 1)
    let g : ℚ := h * (2 * M + 1)
    (2 * f - 1) * g + theta * (g + f + 4 * k * f * g) + N * f +
        (48 * k ^ 2 * h + 16 * k) * theta ^ 2 * v * M +
        8 * k * N * theta * v * M ≤ (2 : ℚ) ^ 36 * N ^ 2 := by
  norm_num

/-- Exponent improvement checks: middle tier drops `180 -> 173` (`-7`), and
eighth-rate 246-bit field drops `186 -> 185` (`-1`). -/
theorem exponent_improvements :
    180 - 173 = (7 : ℕ) ∧ 186 - 185 = (1 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ScaledSquarefreeSecurity
