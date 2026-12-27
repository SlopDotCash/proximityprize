/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaLocatorDimension

Standalone algebraic and parameter checks from `mca-locator-dimension.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaLocatorDimension

/-- Induction step for the lifted-line locator bound: `1 + j * D <= (j + 1) * D`
whenever `1 <= D`. -/
theorem line_locator_induction_step (j D : ℕ) (hD : 1 ≤ D) :
    1 + j * D ≤ (j + 1) * D := by
  nlinarith

/-- Noncollinear triple common-error bound: if `3 * e - 2 * c >= n - d` and `n = t + e`,
`h = t - d`, then `2 * c <= 2 * e - h`. -/
theorem noncollinear_common_error_bound (n t d e h c : ℕ)
    (hn : n = t + e) (hh : t = d + h) (hunion : n - d ≤ 3 * e - 2 * c)
    (hc : 2 * c ≤ 3 * e) : 2 * c + h ≤ 2 * e := by
  omega

/-- Ratio difference identity: with `m = n - c`, `w = t - c`, `e = n - t`,
we have `w - w^2 / m = e * (w / m)`. -/
theorem scalar_coeff_ratio_identity (w m e : ℚ) (hm : m ≠ 0) (he : e = m - w) :
    w - w ^ 2 / m = e * (w / m) := by
  rw [he]
  field_simp [hm]

/-- Cubic ratio identity for MCA coefficients: with `e = m - w`,
`w - w^3 / m^2 = e * (w / m) * (1 + w / m)`. -/
theorem mca_coeff_cubic_identity (w m e : ℚ) (hm : m ≠ 0) (he : e = m - w) :
    w - w ^ 3 / m ^ 2 = e * (w / m) * (1 + w / m) := by
  rw [he]
  field_simp [hm]
  ring

/-- Cubic ratio identity for MCA locators:
`(1 - z) - (1 - z) ^ 3 = (1 - z) * (2 * z - z ^ 2)`. -/
theorem mca_locator_cubic_identity (z : ℚ) :
    (1 - z) - (1 - z) ^ 3 = (1 - z) * (2 * z - z ^ 2) := by
  ring

/-- Exact syndrome-length values `l = t - k` for the four BLS test rows at `n = 2^30`. -/
theorem table_syndrome_lengths :
    553650416 - 2 ^ 29 = 16779504 ∧
    281018368 - 2 ^ 28 = 12582912 ∧
    146800640 - 2 ^ 27 = 12582912 ∧
    73400320 - 2 ^ 26 = 6291456 := by
  decide

/-- At dimension cap 3 and degree `<= 2^108`, verify `2^108 * 532428311151 < 2^147`. -/
theorem degree_108_below_budget_half :
    2 ^ 108 * 532428311151 < 2 ^ 147 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaLocatorDimension
