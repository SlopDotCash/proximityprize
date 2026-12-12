/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for affine overlap counts

The first inequality bounds the overlap of relative maps by their representation
energy. The second keeps the cell sizes in counting distinct ordered pairs.
-/

namespace ProximityGap.PaleyAffineEnergy

open Finset

variable {ι : Type*}

/-- Apply to representation counts μ of relative maps and their overlaps r. -/
theorem relative_energy (s : Finset ι) (μ r : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, μ i * r i) ^ 3 ≤
      (∑ i ∈ s, μ i) * (∑ i ∈ s, μ i ^ 2) * ∑ i ∈ s, r i ^ 3 := by
  let A := ∑ i ∈ s, μ i * r i
  let B := ∑ i ∈ s, μ i * Real.sqrt (r i)
  let C := ∑ i ∈ s, μ i * (r i * Real.sqrt (r i))
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hμ i hi) (hr i hi)
  have hb : B ^ 2 ≤ (∑ i ∈ s, μ i) * A := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hμ
      (fun i hi => mul_nonneg (hμ i hi) (hr i hi)) ?_
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hr i hi)]
    exact le_of_eq (by ring)
  have hc : C ^ 2 ≤ (∑ i ∈ s, μ i ^ 2) * ∑ i ∈ s, r i ^ 3 := by
    refine (sum_mul_sq_le_sq_mul_sq s μ (fun i => r i * Real.sqrt (r i))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hr i hi)]
    exact le_of_eq (by ring)
  have h : A ^ 2 ≤ B * C := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hμ i hi) (Real.sqrt_nonneg _))
      (fun i hi => mul_nonneg (hμ i hi) (mul_nonneg (hr i hi) (Real.sqrt_nonneg _))) ?_
    intro i hi
    apply le_of_eq
    calc
      _ = μ i ^ 2 * r i * r i := by ring
      _ = _ := by
        conv_lhs => rhs; rw [← Real.sq_sqrt (hr i hi)]
        ring
  change A ^ 3 ≤ _
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    have hm := sum_nonneg hμ
    have ht : 0 ≤ ∑ i ∈ s, r i ^ 3 := sum_nonneg fun i hi => pow_nonneg (hr i hi) _
    positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    A ^ 3 * A = (A ^ 2) ^ 2 := by ring
    _ ≤ (B * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = B ^ 2 * C ^ 2 := mul_pow _ _ _
    _ ≤ _ := (mul_le_mul hb hc (sq_nonneg _) ((sq_nonneg _).trans hb)).trans
      (le_of_eq (by ring))

/-- Weighted pair collisions split into a global collinearity term and
a third moment for each pair of cells. Here w is the inverse size product. -/
theorem cell_pairs (s : Finset ι) (x r w : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, w i * x i * r i * (r i - 1)) ^ 2 ≤
      (∑ i ∈ s, x i ^ 2 * r i) * ∑ i ∈ s, w i ^ 2 * r i * (r i - 1) ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (sq_nonneg _) (hr i hi))
    (fun i hi => mul_nonneg (mul_nonneg (sq_nonneg _) (hr i hi)) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

#print axioms relative_energy
#print axioms cell_pairs

end ProximityGap.PaleyAffineEnergy
