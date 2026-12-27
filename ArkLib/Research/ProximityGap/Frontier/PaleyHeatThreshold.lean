/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyHeatThreshold

Standalone algebraic and threshold-exponent checks from `paley-heat-threshold.md`.
All statements are proved directly over `Rat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyHeatThreshold

/-- Transition exponent gap identity: `2 * u - u^2 = 1 - (1 - u)^2`. -/
theorem noise_gain_identity {R : Type*} [CommRing R] (u : R) :
    2 * u - u ^ 2 = 1 - (1 - u) ^ 2 := by
  ring

/-- Transition gap positivity: whenever `zeta * (2 * u - u^2) < 1 / 2`, the gap
`Delta = 1 / 2 - zeta * (2 * u - u^2)` is strictly positive. -/
theorem transition_gap_positive (zeta u : ℚ) (h : zeta * (2 * u - u ^ 2) < 1 / 2) :
    0 < 1 / 2 - zeta * (2 * u - u ^ 2) := by
  linarith

/-- High-probability range strictly contains the expected-mass range for `0 < u <= 1`
and `0 < zeta`: `zeta * u^2 <= zeta * (2 * u - u^2)`. -/
theorem hp_range_contains_expectation (zeta u : ℚ) (hz : 0 < zeta) (hu : u ≤ 1)
    (hu0 : 0 ≤ u) :
    zeta * u ^ 2 ≤ zeta * (2 * u - u ^ 2) := by
  have h1 : u ^ 2 ≤ 2 * u - u ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left h1 (le_of_lt hz)

/-- At `u = 1`, `2 * u - u^2 = 1` and `u^2 = 1`, so both transition conditions reduce
to `zeta < 1 / 2`. -/
theorem transition_at_one (zeta : ℚ) :
    zeta * (2 * (1 : ℚ) - 1 ^ 2) = zeta ∧ zeta * (1 : ℚ) ^ 2 = zeta := by
  constructor <;> ring

/-- Mixed-support square-field exponent identity at `lambda = 0`:
for `0 < u < 1` and `d = 2 - 1 / u`, `(1 - d * u)^2 / (1 - d) = 4 * u * (1 - u)`. -/
theorem mixed_support_exponent_identity (u : ℚ) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    let d := 2 - 1 / u
    (1 - d * u) ^ 2 / (1 - d) = 4 * u * (1 - u) := by
  dsimp only
  have hden : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hnum : 1 - (2 - 1 / u) * u = 2 * (1 - u) := by
    field_simp [hu0]
    ring
  have hbot : 1 - (2 - 1 / u) = (1 - u) / u := by
    field_simp [hu0]
    ring
  rw [hnum, hbot]
  field_simp [hu0, hden]
  ring

/-- Exponent bound on the square-field example: for `0 <= u <= 2` and `0 <= zeta`,
`zeta * (1 - u)^2 <= zeta`. -/
theorem subfield_row_exponent (zeta u : ℚ)
    (hu : 0 ≤ u) (hu2 : u ≤ 2) (hz : 0 ≤ zeta) :
    zeta * (1 - u) ^ 2 ≤ zeta := by
  have h1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
  nlinarith

end ArkLib.Research.ProximityGap.Frontier.PaleyHeatThreshold
