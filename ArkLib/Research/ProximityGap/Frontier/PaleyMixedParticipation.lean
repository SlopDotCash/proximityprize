/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Weighted overlap for the Paley Gram bound

The collision bound in the
[mixed participation argument](../../../../docs/research/proximity-gap/paley-mixed-participation.md)
holds for arbitrary weights in the unit interval. For the indicator of B in
an abelian group, cross counts the intersection of B with a translate of A.
The complete character moment is a separate step.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyMixedParticipation

open Finset

variable {G : Type*} [Group G]

/-- Mass on a translate of A. -/
def cross (A : Finset G) (f : G → ℝ) (z : G) : ℝ :=
  ∑ b ∈ A, f (z * b)

/-- Unnormalized weight with one column constraint. -/
def single (A : Finset G) (f : G → ℝ) (z : G) : ℝ :=
  ∑ a ∈ A, cross A f (z / a)

/-- Unnormalized weight with both column constraints. -/
def overlap (A : Finset G) (f : G → ℝ) (z t : G) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, f (z / a * b) * f (t / a * b)

variable [Fintype G] (A : Finset G) (f : G → ℝ)

/-- Summing out the second column contributes exactly the total mass. -/
theorem marginal (z : G) :
    ∑ t, overlap A f z t = (∑ t, f t) * single A f z := by
  unfold overlap single cross
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, mul_comm (∑ t, f t)]
  have h : ∑ t, f (t / a * b) = ∑ t, f t :=
    ((Equiv.divRight a).trans (Equiv.mulRight b)).sum_comp f
  rw [h]

/-- Cauchy on the translates preserves the mixed energy. -/
theorem single_second_moment :
    ∑ z, single A f z ^ 2 ≤ (A.card : ℝ) ^ 2 * ∑ z, cross A f z ^ 2 := by
  calc
    _ ≤ ∑ z, (A.card : ℝ) * ∑ a ∈ A, cross A f (z / a) ^ 2 := by
      refine sum_le_sum fun z _ => ?_
      simpa [single] using
        (sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun a => cross A f (z / a)))
    _ = _ := by
      rw [← mul_sum, sum_comm]
      have reindex (a : G) :
          ∑ z, cross A f (z / a) ^ 2 = ∑ z, cross A f z ^ 2 :=
        (Equiv.divRight a).sum_comp (fun z => cross A f z ^ 2)
      simp_rw [reindex, sum_const, nsmul_eq_mul]
      ring

/-- No symmetry between the two sets and no doubling hypothesis are needed. -/
theorem collision (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    ∑ z, ∑ t, overlap A f z t ^ 2 ≤
      (∑ t, f t) * (A.card : ℝ) ^ 2 * ∑ z, cross A f z ^ 2 := by
  calc
    _ ≤ ∑ z, (∑ t, f t) * single A f z ^ 2 := by
      refine sum_le_sum fun z _ => ?_
      calc
        _ ≤ ∑ t, overlap A f z t * single A f z := by
          refine sum_le_sum fun t _ => ?_
          have hn : 0 ≤ overlap A f z t :=
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h₀ _) (h₀ _)
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
              mul_le_of_le_one_right (h₀ _) (h₁ _)) hn
        _ = _ := by rw [← sum_mul, marginal, sq, mul_assoc]
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc (∑ t, f t)]
      exact mul_le_mul_of_nonneg_left (single_second_moment A f)
        (sum_nonneg fun _ _ => h₀ _)

#print axioms marginal
#print axioms single_second_moment
#print axioms collision

end ProximityGap.PaleyMixedParticipation
