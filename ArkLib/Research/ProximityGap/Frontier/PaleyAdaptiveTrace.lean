/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A fourth trace for weights selected after seeing the parameter

The weights need only an energy bound on each side. The summed estimate uses a
diagonal and an off-diagonal budget on the second moments of row correlations.
-/

namespace ProximityGap.PaleyAdaptiveTrace

open Finset

variable {ι κ τ : Type*}

/-- Inner product on the column set. -/
noncomputable def gram (B : Finset κ) (K : ι → κ → ℝ) (x z : ι) :=
  ∑ y ∈ B, K x y * K z y

/-- The fourth trace bounds a weighted rectangle on arbitrary row and column sets. -/
theorem rectangle (A : Finset ι) (B : Finset κ) (K : ι → κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    (∑ y ∈ B, v y * ∑ x ∈ A, u x * K x y) ^ 4 ≤
      (∑ y ∈ B, v y ^ 2) ^ 2 * (∑ x ∈ A, u x ^ 2) ^ 2 *
        ∑ x ∈ A, ∑ z ∈ A, gram B K x z ^ 2 := by
  let f (y : κ) := ∑ x ∈ A, u x * K x y
  have expand : ∑ y ∈ B, f y ^ 2 =
      ∑ e ∈ A ×ˢ A, (u e.1 * u e.2) * gram B K e.1 e.2 := by
    unfold f
    simp_rw [sq, sum_mul_sum, sum_comm (s := B) (t := A)]
    rw [sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    simp only [gram, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have hu : (∑ e ∈ A ×ˢ A, (u e.1 * u e.2) ^ 2) = (∑ x ∈ A, u x ^ 2) ^ 2 := by
    rw [sum_product, pow_two (∑ x ∈ A, u x ^ 2), sum_mul_sum]
    simp only [mul_pow]
  have h := sum_mul_sq_le_sq_mul_sq (A ×ˢ A)
    (fun e => u e.1 * u e.2) (fun e => gram B K e.1 e.2)
  rw [← expand, hu, sum_product] at h
  have hcs := pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq B v f) 2
  rw [← pow_mul, mul_pow] at hcs
  rw [mul_assoc]
  exact hcs.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

/-- Only the weights can change freely with the parameter. The estimate on row
correlations is for the original kernel with no adaptive weights. -/
theorem adaptive_moment [DecidableEq ι] (T : Finset τ) (A : Finset ι) (B : Finset κ)
    (K : τ → ι → κ → ℝ) (u : τ → ι → ℝ) (v : τ → κ → ℝ)
    (hu : ∀ t ∈ T, ∑ x ∈ A, u t x ^ 2 ≤ (A.card : ℝ))
    (hv : ∀ t ∈ T, ∑ y ∈ B, v t y ^ 2 ≤ (B.card : ℝ))
    (D E : ℝ)
    (h : ∀ x ∈ A, ∀ z ∈ A, ∑ t ∈ T, gram B (K t) x z ^ 2 ≤
      (if x = z then D else 0) + E) :
    ∑ t ∈ T, (∑ y ∈ B, v t y * ∑ x ∈ A, u t x * K t x y) ^ 4 ≤
      (B.card : ℝ) ^ 2 * A.card ^ 2 * (A.card * (D + A.card * E)) := by
  calc
    _ ≤ ∑ t ∈ T, (B.card : ℝ) ^ 2 * A.card ^ 2 *
          ∑ x ∈ A, ∑ z ∈ A, gram B (K t) x z ^ 2 := by
        refine sum_le_sum fun t ht => (rectangle A B (K t) (u t) (v t)).trans ?_
        have hv' := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (hv t ht) 2
        have hu' := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (hu t ht) 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul hv' hu' (sq_nonneg _) (sq_nonneg _))
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp_rw [sum_comm (s := T) (t := A)]
        calc
          _ ≤ ∑ x ∈ A, ∑ z ∈ A, ((if x = z then D else 0) + E) :=
            sum_le_sum fun x hx => sum_le_sum fun z hz => h x hx z hz
          _ = _ := by
            have row (x : ι) (hx : x ∈ A) :
                ∑ z ∈ A, ((if x = z then D else 0) + E) = D + A.card * E := by
              simp [sum_add_distrib, hx, nsmul_eq_mul]
            rw [sum_congr rfl row, sum_const, nsmul_eq_mul]

#print axioms adaptive_moment

end ProximityGap.PaleyAdaptiveTrace
