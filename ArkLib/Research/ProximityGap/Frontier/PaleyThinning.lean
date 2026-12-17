/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyTwoScales

/-! # Transferring a collision estimate from sampled rectangles

Each valid four-site label has the same inclusion probability. For
overlapping sets the correct mixture uses the number of surviving
quadruples in each sample. It need not use uniform weights.
-/
set_option autoImplicit false
namespace ProximityGap.PaleyThinning
open Finset
variable {I X : Type*} [Fintype I] [Fintype X]

theorem mixture (w : I → ℝ) (p : I → X → ℝ) {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∀ i, ∑ x, p i x ^ 2 ≤ C) :
    ∑ x, (∑ i, w i * p i x)^2 ≤ C := by
  calc
    _ ≤ ∑ x, ∑ i, w i * p i x ^ 2 :=
      sum_le_sum fun x _ => PaleyTwoScales.mean_square w (fun i => p i x) hw hs
    _ = ∑ i, w i * ∑ x, p i x ^ 2 := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i, w i * C := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ = C := by rw [← sum_mul, hs, one_mul]

/-- The sampled counts in every column equal the population law
times a common normalizer. Each row counts its surviving tuples. -/
theorem from_counts (w : I → ℝ) (p : I → X → ℝ) (q : X → ℝ) (T C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < T) (hs : ∑ i, w i = T)
    (hm : ∀ x, ∑ i, w i * p i x = T * q x)
    (hc : ∀ i, ∑ x, p i x ^ 2 ≤ C) :
    ∑ x, q x ^ 2 ≤ C := by
  have mass : ∑ i, w i / T = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, hs, mul_inv_cancel₀ ht.ne']
  have mix : ∀ x, ∑ i, w i / T * p i x = q x := by
    intro x
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul, hm]
    rw [← div_eq_mul_inv, mul_div_cancel_left₀ _ ht.ne']
  have e := mixture (fun i => w i / T) p (fun i => div_nonneg (hw i) ht.le) mass hc
  simpa only [mix] using e

#print axioms mixture
#print axioms from_counts
end ProximityGap.PaleyThinning
