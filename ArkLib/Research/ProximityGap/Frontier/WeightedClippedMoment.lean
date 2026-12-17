/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Direct weighted clipped moments

The weighted loss of a clipped site correction admits its own square
majorant. These finite inequalities use explicit moment inputs; they do
not assert an operational MCA threshold or a surface intersection theorem.
-/
set_option autoImplicit false
namespace ProximityGap.WeightedClippedMoment
open Finset

/-- The identity behind the direct weighted deficit estimate. -/
theorem weighted_square_identity (a h x : ℝ) :
    a ^ 2 * (x - h) ^ 2 - 4 * h * (h - a) * x * (a - x) = ((2 * h - a) * x - a * h) ^ 2 := by
  ring

/-- A quadratic upper bound for the weighted positive-part loss. -/
theorem weighted_positive_part (a h x : ℝ) :
    4 * h * (h - a) * (x * max (a - x) 0) ≤ a ^ 2 * (x - h) ^ 2 := by
  by_cases hx : 0 ≤ a - x
  · rw [max_eq_left hx]
    have := sq_nonneg ((2 * h - a) * x - a * h)
    rw [← weighted_square_identity] at this
    nlinarith only [this]
  · rw [max_eq_right (le_of_not_ge hx)]
    simp only [mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The actual clipping loss is bounded without replacing its weight by `a`.
At order zero the weighted loss is exactly zero. -/
theorem clipping_loss (l x : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) :
    x * (l - min l (max (x - 1) 0)) ≤ x * max (l + 1 - x) 0 := by
  apply mul_le_mul_of_nonneg_left _ hx
  by_cases h1 : 0 ≤ x - 1
  · rw [max_eq_left h1]
    by_cases h2 : l ≤ x - 1
    · rw [min_eq_left h2]
      simp
    · rw [min_eq_right (le_of_not_ge h2), max_eq_left (by linarith : 0 ≤ l + 1 - x)]
      linarith
  · rw [max_eq_right (le_of_not_ge h1), min_eq_right hl,
      max_eq_left (by linarith : 0 ≤ l + 1 - x)]
    linarith

/-- Combine the factorial moment upper bound and first moment lower bound.
The sign guard `1 ≤ 2*h` is essential when replacing the first moment. -/
theorem centered_moment_bound {I : Type*} (S : Finset I) (x : I → ℝ)
    (h first second : ℝ) (hh : 1 ≤ 2 * h)
    (hfirst : first ≤ ∑ i ∈ S, x i)
    (hsecond : (∑ i ∈ S, x i * (x i - 1)) ≤ second) :
    (∑ i ∈ S, (x i - h) ^ 2) ≤ second + (S.card : ℝ) * h ^ 2 - (2 * h - 1) * first := by
  have hm := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 * h - 1 by linarith)
  have identity : (∑ i ∈ S, (x i - h) ^ 2) =
      (∑ i ∈ S, x i * (x i - 1)) + (S.card : ℝ) * h ^ 2 - (2 * h - 1) * (∑ i ∈ S, x i) := by
    calc
      _ = ∑ i ∈ S, (x i * (x i - 1) + h ^ 2 - (2 * h - 1) * x i) := by
        apply sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [identity]
  linarith

/-- A finite weighted clipping estimate from the two available moments. -/
theorem weighted_clipping_bound {I : Type*} (S : Finset I) (x : I → ℝ)
    (l h first second : ℝ) (hl : 0 ≤ l) (hh : l + 1 < h)
    (hx : ∀ i ∈ S, 0 ≤ x i)
    (hfirst : first ≤ ∑ i ∈ S, x i)
    (hsecond : (∑ i ∈ S, x i * (x i - 1)) ≤ second) :
    4 * h * (h - (l + 1)) * (∑ i ∈ S, x i * (l - min l (max (x i - 1) 0))) ≤
      (l + 1) ^ 2 * (second + (S.card : ℝ) * h ^ 2 - (2 * h - 1) * first) := by
  have hfac : 0 ≤ 4 * h * (h - (l + 1)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hp : ∀ i ∈ S,
      4 * h * (h - (l + 1)) * (x i * (l - min l (max (x i - 1) 0))) ≤
        (l + 1) ^ 2 * (x i - h) ^ 2 := by
    intro i hi
    exact (mul_le_mul_of_nonneg_left (clipping_loss l (x i) hl (hx i hi)) hfac).trans
      (weighted_positive_part (l + 1) h (x i))
  have hs := sum_le_sum hp
  simp only [← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (centered_moment_bound S x h first second (by linarith) hfirst hsecond)
    (sq_nonneg _))

/-- For the same quadratic numerator the new coefficient is smaller than
multiplying the unweighted loss by its largest possible order. -/
theorem coefficient_improvement (a h : ℝ) (ha : 0 < a) (hh : a < h) :
    a ^ 2 < a * h := by nlinarith

/-- Failed quotient interpolation retains its positive plane-degree term.
Endpoint ratio certificates extend across a concave weight interval. -/
theorem quotient_plane_ratio (A delta m mlo I kappa x z W fx fz f theta : ℝ)
    (hA : 0 ≤ A) (hd : 0 < delta) (hm : mlo ≤ m)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (weight : W = (1 - theta) * x + theta * z)
    (concave : (1 - theta) * fx + theta * fz ≤ f)
    (left : delta * kappa * x ≤ A * mlo + fx)
    (right : delta * kappa * z ≤ A * mlo + fz)
    (failed : A * m + f ≤ delta * I) : kappa * W ≤ I := by
  have h : delta * (kappa * W) ≤ delta * I := by
    calc
      _ = (1 - theta) * (delta * kappa * x) + theta * (delta * kappa * z) := by
        rw [weight]
        ring
      _ ≤ (1 - theta) * (A * mlo + fx) + theta * (A * mlo + fz) :=
        add_le_add (mul_le_mul_of_nonneg_left left (by linarith))
          (mul_le_mul_of_nonneg_left right ht0)
      _ = A * mlo + ((1 - theta) * fx + theta * fz) := by ring
      _ ≤ A * m + f := add_le_add (mul_le_mul_of_nonneg_left hm hA) concave
      _ ≤ delta * I := failed
  nlinarith only [h, hd]

set_option format.width 240
#print axioms weighted_square_identity
#print axioms weighted_positive_part
#print axioms clipping_loss
#print axioms centered_moment_bound
#print axioms weighted_clipping_bound
#print axioms coefficient_improvement
#print axioms quotient_plane_ratio
end ProximityGap.WeightedClippedMoment
