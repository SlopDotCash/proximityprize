/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Joint Transfer Arithmetic for 256-Root Locator Comparisons

Formalizes the elementary norm floor, Gram-Schmidt integer rounding bounds,
characteristic-zero vs finite-field degree obstruction, and displacement count
checks from the joint 256-root locator transfer note.

Main results:
- `mu256_joint_norm_floor`: if `|w i| ≤ 1` for all `i ∈ S`, then
  `∑ i ∈ S, (w i)^2 ≤ S.card`.
- `mu256_joint_rounding_linear`: `max 0 (|v| - E) ≤ |v + err|` whenever
  `|err| ≤ E`.
- `mu256_joint_rounding_sq_lower`: `0 ≤ d_lo ≤ d` and `0 ≤ a_lo ≤ a` imply
  `d_lo * a_lo^2 ≤ d * a^2`.
- `mu256_joint_scaled_error`: if `|8192 * μ i - q i| ≤ 1` for every `i ∈ S`,
  then `|∑ i ∈ S, (8192 * μ i - q i) * v i| ≤ ∑ i ∈ S, |v i|`.
- `mu256_joint_deg_obstruction`: `256 / 4 - 1 = 63` and `10 < 63`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- On the `254` sites outside the two tested centers, any signed indicator
vector `w` with `|w i| ≤ 1` has squared Euclidean norm at most `S.card`. -/
theorem mu256_joint_norm_floor {ι : Type*} (S : Finset ι) (w : ι → ℤ)
    (hw : ∀ i ∈ S, |w i| ≤ 1) :
    ∑ i ∈ S, w i ^ 2 ≤ S.card := by
  calc ∑ i ∈ S, w i ^ 2
      ≤ ∑ _i ∈ S, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hw i hi
        nlinarith [abs_le.mp h]
    _ = S.card := by simp

/-- Triangle-inequality lower bound on the absolute linear form after rounding
error bounded by `E`. -/
theorem mu256_joint_rounding_linear (v err E : ℝ) (herr : |err| ≤ E) :
    max 0 (|v| - E) ≤ |v + err| := by
  apply max_le
  · exact abs_nonneg _
  · have htri : |v| ≤ |v + err| + |err| := by
      have := abs_add_le (v + err) (-err)
      simpa [add_assoc, abs_neg] using this
    linarith

/-- Lower bound on a nonnegative weighted square after rounding both the
Gram-Schmidt weight `d` and absolute linear form `a` downward. -/
theorem mu256_joint_rounding_sq_lower (d d_lo a a_lo : ℝ)
    (hd_lo : 0 ≤ d_lo) (hd : d_lo ≤ d)
    (ha_lo : 0 ≤ a_lo) (ha : a_lo ≤ a) :
    d_lo * a_lo ^ 2 ≤ d * a ^ 2 := by
  have hsq : a_lo ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha_lo ha 2
  exact mul_le_mul hd hsq (sq_nonneg a_lo) (by linarith)

/-- Rounding every Gram-Schmidt coefficient `8192 * μ i` toward zero yields an
integer vector `q` with total scaled linear-form error at most `∑ |v i|`. -/
theorem mu256_joint_scaled_error {ι : Type*} (S : Finset ι)
    (μ q v : ι → ℝ)
    (hround : ∀ i ∈ S, |8192 * μ i - q i| ≤ 1) :
    |∑ i ∈ S, (8192 * μ i - q i) * v i| ≤ ∑ i ∈ S, |v i| := by
  calc |∑ i ∈ S, (8192 * μ i - q i) * v i|
      ≤ ∑ i ∈ S, |(8192 * μ i - q i) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |8192 * μ i - q i| * |v i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]
    _ ≤ ∑ i ∈ S, 1 * |v i| := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hround i hi) (abs_nonneg _)
    _ = ∑ i ∈ S, |v i| := by simp

/-- Degree obstruction separating the characteristic-zero three-centre bound
(`10`) from the finite-field rotation requirement (`256 / 4 - 1 = 63`). -/
theorem mu256_joint_deg_obstruction :
    256 / 4 - 1 = 63 ∧ 10 < 63 ∧ 256 - 2 = 254 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
