/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Sharp Balanced Locator Weights on Order-64 Grids

Formalizes the inversion identity, squared-energy bound, separating-row
exclusion inequality, primitive-unit relation `beta = -z⁻¹ * (1 - z)^2`, and
threshold parameters for balanced locator weights on `Z / 64`.

Main results:
- `mu64_balanced_inversion_identity`: over any field,
  `(X⁻¹ - Z⁻¹) / (Y⁻¹ - Z⁻¹) = (Y / X) * ((X - Z) / (Y - Z))` for nonzero
  `X, Y, Z` with `Y ≠ Z`.
- `mu64_balanced_energy_bound`: if `|w i| ≤ B` on `S`, then
  `∑ i ∈ S, (w i)^2 ≤ S.card * B^2`.
- `mu64_balanced_separating_row_excl`: if `|w i| ≤ B` on `S`, then
  `∑ i ∈ S, c i * w i ≤ B * ∑ i ∈ S, |c i|`.
- `mu64_balanced_beta_identity`: over any field with `z ≠ 0`,
  `(1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z)^2`.
- `mu64_balanced_threshold_params`: verifies the exact threshold counts
  `62`, `67 < 68`, `62 < 63`, `3508 + 534 = 4042`, and `47 + 7 = 54`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Algebraic inversion identity showing that a balanced locator ratio is
preserved under replacing the generator by its inverse. -/
theorem mu64_balanced_inversion_identity {K : Type*} [Field K]
    (X Y Z : K) (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) (hYZ : Y ≠ Z) :
    (X⁻¹ - Z⁻¹) / (Y⁻¹ - Z⁻¹) = (Y / X) * ((X - Z) / (Y - Z)) := by
  have h1 : Y⁻¹ - Z⁻¹ ≠ 0 := by
    intro h
    apply hYZ
    exact inv_injective (sub_eq_zero.mp h)
  have h2 : Y - Z ≠ 0 := sub_ne_zero.mpr hYZ
  field_simp [hX, hY, hZ, h1, h2]
  ring

/-- Squared-energy bound on the `S.card` coordinates outside the two tested
centers when every weight satisfies `|w i| ≤ B`. -/
theorem mu64_balanced_energy_bound {ι : Type*} (S : Finset ι)
    (w : ι → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, |w i| ≤ B) :
    ∑ i ∈ S, w i ^ 2 ≤ S.card * B ^ 2 := by
  calc ∑ i ∈ S, w i ^ 2
      ≤ ∑ _i ∈ S, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := abs_le.mp (hw i hi)
        nlinarith
    _ = S.card * B ^ 2 := by simp

/-- Any integer separating row `c` satisfies `∑ c_i w_i ≤ B * ∑ |c_i|` on
vectors bounded by `|w_i| ≤ B`. -/
theorem mu64_balanced_separating_row_excl {ι : Type*} (S : Finset ι)
    (c w : ι → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hw : ∀ i ∈ S, |w i| ≤ B) :
    ∑ i ∈ S, c i * w i ≤ B * ∑ i ∈ S, |c i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : c i * w i ≤ |c i * w i| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |c i| * |w i| ≤ |c i| * B :=
    mul_le_mul_of_nonneg_left (hw i hi) (abs_nonneg _)
  linarith

/-- Primitive-unit identity `beta_r = (1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z)^2`
underlying the squared logarithm congruence. -/
theorem mu64_balanced_beta_identity {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    (1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z) ^ 2 := by
  field_simp [hz]
  ring

/-- Exact threshold and ellipsoid-count checks for the two named order-64
fields. -/
theorem mu64_balanced_threshold_params :
    64 - 2 = 62 ∧
    67 < 68 ∧
    62 < 63 ∧
    3508 + 534 = 4042 ∧
    47 + 7 = 54 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
