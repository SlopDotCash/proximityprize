/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed slope bounds for affine amplification

Both the off-diagonal collision estimate and the estimate for a union
of translates reduce to the same inequality over the set of slopes.
-/

namespace ProximityGap.PaleyMixedSlopes

open Finset

variable {ι : Type*}

/-- At a fixed slope, use only intercepts where the partner occurs at least twice.
The weight is the source multiplicity, bounded by M. -/
theorem intercept (s : Finset ι) (x y : ι → ℝ) (M n : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∀ i ∈ s, x i ≤ M) (hn : ∀ i ∈ s, y i ≤ n) :
    (∑ i ∈ s, x i * (y i) ^ 2) ^ 3 ≤
      n * (∑ i ∈ s, x i * y i) ^ 2 * (M * ∑ i ∈ s, (y i) ^ 3) := by
  let S := ∑ i ∈ s, x i * y i
  let V := ∑ i ∈ s, x i * y i ^ 2
  let W := ∑ i ∈ s, x i * y i ^ 3
  have hv : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg (hx i hi) (sq_nonneg _)
  have hs : 0 ≤ S := sum_nonneg fun i hi => mul_nonneg (hx i hi) (hy i hi)
  have h₀ : V ≤ n * S := by
    unfold S V
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    exact le_trans (le_of_eq (show x i * y i ^ 2 = y i * (x i * y i) by ring))
      (mul_le_mul_of_nonneg_right (hn i hi) (mul_nonneg (hx i hi) (hy i hi)))
  have h₁ : W ≤ M * ∑ i ∈ s, (y i) ^ 3 := by
    unfold W
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (pow_nonneg (hy i hi) _)
  have h₂ : V ^ 2 ≤ S * W := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hx i hi) (hy i hi))
      (fun i hi => mul_nonneg (hx i hi) (pow_nonneg (hy i hi) _)) ?_
    intro i _
    exact le_of_eq (by ring)
  calc
    V ^ 3 = V * V ^ 2 := by ring
    _ ≤ (n * S) * (S * (M * ∑ i ∈ s, (y i) ^ 3)) :=
      mul_le_mul h₀ (h₂.trans (mul_le_mul_of_nonneg_left h₁ hs))
        (sq_nonneg _) (hv.trans h₀)
    _ = _ := by change _ = n * S ^ 2 * _; ring

/-- Hölder with exponents 2, 6 and 3, in a form that allows zero weights
and avoids division by an empty slope multiplicity. -/
theorem slope (s : Finset ι) (d v μ e : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hm : ∀ i ∈ s, 0 ≤ μ i)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (h : ∀ i ∈ s, v i ^ 3 ≤ μ i * e i) :
    (∑ i ∈ s, d i * v i) ^ 6 ≤
      (∑ i ∈ s, d i ^ 2) ^ 3 * (∑ i ∈ s, μ i ^ 2) * (∑ i ∈ s, e i) ^ 2 := by
  let V := ∑ i ∈ s, v i ^ 2
  let M := ∑ i ∈ s, μ i ^ 2
  let E := ∑ i ∈ s, e i
  let U := ∑ i ∈ s, μ i * v i
  have h₀ : V ^ 2 ≤ U * E := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hm i hi) (hv i hi)) he ?_
    intro i hi
    calc
      (v i ^ 2) ^ 2 = v i * v i ^ 3 := by ring
      _ ≤ v i * (μ i * e i) := mul_le_mul_of_nonneg_left (h i hi) (hv i hi)
      _ = _ := by ring
  have h₁ : U ^ 2 ≤ M * V := sum_mul_sq_le_sq_mul_sq s μ v
  have h₂ : V ^ 3 ≤ M * E ^ 2 := by
    rcases (show 0 ≤ V by unfold V; positivity).eq_or_lt with hz | hp
    · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
      unfold M
      positivity
    apply le_of_mul_le_mul_right _ hp
    calc
      V ^ 3 * V = (V ^ 2) ^ 2 := by ring
      _ ≤ (U * E) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₀ 2
      _ = U ^ 2 * E ^ 2 := mul_pow _ _ _
      _ ≤ (M * V) * E ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = _ := by ring
  have hc := pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq s d v) 3
  rw [← pow_mul, mul_pow] at hc
  rw [mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

#print axioms intercept
#print axioms slope

end ProximityGap.PaleyMixedSlopes
