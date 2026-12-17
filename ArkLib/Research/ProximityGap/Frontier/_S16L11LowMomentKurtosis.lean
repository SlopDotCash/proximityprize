/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib

/-!
# S16 lane 11: the low-moment face of the period family is the depth-two (kurtosis) rung

Swarm 2026-12-16, lane 11.  The papers of this lane (arXiv:2608.15807, 2611.05492,
2609.15937) decide between "better than square-root cancellation" (first absolute moment
`o(√N)`) and Gaussian behaviour by an energy criterion.  For a real finite family
`a : ι → ℝ` (here: the periods `η_b`, `b ≠ 0`) the elementary content of that dichotomy is
the following pair of inequalities.

* `sum_sq_cube_le` : `(∑ a²)³ ≤ (∑ |a|)² * ∑ a⁴`  (Hölder, proved by two Cauchy–Schwarz
  steps).
* `l1_floor_of_kurtosis` : if `N * ∑ a⁴ ≤ κ * (∑ a²)²` (kurtosis at most `κ`, `N` the number
  of terms) then `N * ∑ a² ≤ κ * (∑ |a|)²`, i.e. `mean |a| ≥ √(mean a² / κ)`: bounded kurtosis
  forbids better than square-root cancellation in the first moment.
* `kurtosis_le_of_sup` : if `|a i| ≤ M` for all `i` then `∑ a⁴ ≤ M² * ∑ a²`: the fourth moment
  is the cheapest moment that sees the maximum.

Consequence for the period family of `μ_n` (recorded in the lane report, not proved here):
the first absolute moment of `η_b` is at the Gaussian scale `√n` as soon as the
DC-subtracted additive energy is `O(n²)`, which is the depth-two rung of the Wick ladder
(`PeriodKurtosisBound` in `_R348PeriodSquareRecursion`).  The low-moment question and the
sup question sit at opposite ends of the same ladder (depth `2` versus depth `log p`); no
low moment enters the sup bound.

No bound on any period is proved in this file.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L11LowMomentKurtosis

open Finset

variable {ι : Type*}

/-- Cauchy–Schwarz with weight `|a|`: `(∑ a²)² ≤ (∑ |a|) * ∑ |a|³`. -/
theorem sum_sq_sq_le (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i ^ 2) ^ 2 ≤ (∑ i ∈ s, |a i|) * ∑ i ∈ s, |a i| ^ 3 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => abs_nonneg _)
    (fun i _ => pow_nonneg (abs_nonneg _) 3) fun i _ => ?_
  have h : a i ^ 2 = |a i| ^ 2 := (sq_abs (a i)).symm
  rw [h]
  exact le_of_eq (by ring)

/-- Cauchy–Schwarz: `(∑ |a|³)² ≤ (∑ a²) * ∑ a⁴`. -/
theorem sum_cube_sq_le (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, |a i| ^ 3) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, a i ^ 4 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => sq_nonneg _)
    (fun i _ => by positivity) fun i _ => ?_
  have h : a i ^ 2 = |a i| ^ 2 := (sq_abs (a i)).symm
  have h4 : a i ^ 4 = |a i| ^ 4 := by
    rw [show a i ^ 4 = (a i ^ 2) ^ 2 by ring, h]
    ring
  rw [h, h4]
  exact le_of_eq (by ring)

/-- **Hölder floor for the first moment.** `(∑ a²)³ ≤ (∑ |a|)² * ∑ a⁴`. -/
theorem sum_sq_cube_le (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i ^ 2) ^ 3 ≤ (∑ i ∈ s, |a i|) ^ 2 * ∑ i ∈ s, a i ^ 4 := by
  set A := ∑ i ∈ s, |a i| with hA
  set B := ∑ i ∈ s, a i ^ 2 with hB
  set C := ∑ i ∈ s, |a i| ^ 3 with hC
  set E := ∑ i ∈ s, a i ^ 4 with hE
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) 3
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => by positivity
  have h1 : B ^ 2 ≤ A * C := sum_sq_sq_le s a
  have h2 : C ^ 2 ≤ B * E := sum_cube_sq_le s a
  rcases hB0.eq_or_lt with hz | hpos
  · rw [← hz]
    have : (0 : ℝ) ≤ A ^ 2 * E := by positivity
    simpa using this
  · -- B⁴ ≤ A² C² ≤ A² B E, then cancel B > 0
    have h3 : B ^ 4 ≤ A ^ 2 * (B * E) := by
      calc B ^ 4 = (B ^ 2) ^ 2 := by ring
        _ ≤ (A * C) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = A ^ 2 * C ^ 2 := by ring
        _ ≤ A ^ 2 * (B * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : B * B ^ 3 ≤ B * (A ^ 2 * E) := by
      calc B * B ^ 3 = B ^ 4 := by ring
        _ ≤ A ^ 2 * (B * E) := h3
        _ = B * (A ^ 2 * E) := by ring
    exact le_of_mul_le_mul_left h4 hpos

/-- **Bounded kurtosis forbids better than square-root cancellation in the first moment.**
If `N * ∑ a⁴ ≤ κ * (∑ a²)²` then `N * ∑ a² ≤ κ * (∑ |a|)²`. -/
theorem l1_floor_of_kurtosis (s : Finset ι) (a : ι → ℝ) {N κ : ℝ} (hN : 0 ≤ N)
    (hk : N * ∑ i ∈ s, a i ^ 4 ≤ κ * (∑ i ∈ s, a i ^ 2) ^ 2) :
    N * ∑ i ∈ s, a i ^ 2 ≤ κ * (∑ i ∈ s, |a i|) ^ 2 := by
  have hH := sum_sq_cube_le s a
  set A := ∑ i ∈ s, |a i| with hA
  set B := ∑ i ∈ s, a i ^ 2 with hB
  set E := ∑ i ∈ s, a i ^ 4 with hE
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => by positivity
  rcases hB0.eq_or_lt with hz | hpos
  · -- B = 0: then κ * A² ≥ 0 is needed; A = 0 as well since every a i = 0
    have hall : ∀ i ∈ s, a i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hz.symm
    have hA0 : A = 0 := by
      rw [hA]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := hall i hi
      rw [pow_eq_zero_iff (by norm_num)] at this
      rw [this, abs_zero]
    rw [← hz, hA0]
    simp
  · -- N B³ ≤ N A² E ≤ A² κ B², cancel B² > 0
    have h1 : N * B ^ 3 ≤ A ^ 2 * (κ * B ^ 2) := by
      calc N * B ^ 3 ≤ N * (A ^ 2 * E) := mul_le_mul_of_nonneg_left hH hN
        _ = A ^ 2 * (N * E) := by ring
        _ ≤ A ^ 2 * (κ * B ^ 2) := mul_le_mul_of_nonneg_left hk (by positivity)
    have h2 : B ^ 2 * (N * B) ≤ B ^ 2 * (κ * A ^ 2) := by
      calc B ^ 2 * (N * B) = N * B ^ 3 := by ring
        _ ≤ A ^ 2 * (κ * B ^ 2) := h1
        _ = B ^ 2 * (κ * A ^ 2) := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)

/-- The fourth moment sees the maximum: `∑ a⁴ ≤ M² * ∑ a²` when `|a i| ≤ M`. -/
theorem kurtosis_le_of_sup (s : Finset ι) (a : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ s, |a i| ≤ M) :
    ∑ i ∈ s, a i ^ 4 ≤ M ^ 2 * ∑ i ∈ s, a i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : a i ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (a i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM i hi) 2
  calc a i ^ 4 = a i ^ 2 * a i ^ 2 := by ring
    _ ≤ M ^ 2 * a i ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

#print axioms sum_sq_cube_le
#print axioms l1_floor_of_kurtosis
#print axioms kurtosis_le_of_sup

end ArkLib.ProximityGap.Frontier.S16L11LowMomentKurtosis
