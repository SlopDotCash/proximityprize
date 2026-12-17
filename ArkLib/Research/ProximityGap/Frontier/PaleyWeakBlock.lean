/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # A mixed four-edge sum with a weak cross matrix

The operator hypothesis is in squared, unnormalized form. Use R and S for
the two internal character matrices including the two pairs of vertex
weights, and B for the conjugated rectangular character matrix.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyWeakBlock

variable {I J : Type*}

theorem fourEdge (A : Finset I) (C : Finset J) (R : I → I → ℂ)
    (S : J → J → ℂ) (B : I → J → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ v : J → ℂ, (∑ a ∈ A, ‖∑ b ∈ C, B a b * v b‖ ^ 2) ≤
      K * ∑ b ∈ C, ‖v b‖ ^ 2) :
    ‖∑ a ∈ A, ∑ r ∈ A, ∑ s ∈ C, ∑ b ∈ C,
      R a r * S b s * B a s * B r b‖ ^ 2 ≤
      (∑ a ∈ A, ∑ r ∈ A, ‖R a r‖ ^ 2) *
      (K * (K * ∑ s ∈ C, ∑ b ∈ C, ‖S b s‖ ^ 2)) := by
  let V := fun r s => ∑ b ∈ C, B r b * S b s
  let T := fun a r => ∑ s ∈ C, B a s * V r s
  have ht : (∑ a ∈ A, ∑ r ∈ A, ‖T a r‖ ^ 2) ≤
      K * (K * ∑ s ∈ C, ∑ b ∈ C, ‖S b s‖ ^ 2) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ r ∈ A, K * ∑ s ∈ C, ‖V r s‖ ^ 2 :=
        sum_le_sum fun r _ => hB (V r)
      _ = K * ∑ s ∈ C, ∑ r ∈ A, ‖V r s‖ ^ 2 := by rw [← mul_sum, sum_comm]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [mul_sum]
        exact sum_le_sum fun s _ => hB (fun b => S b s)
  have he :
      (∑ a ∈ A, ∑ r ∈ A, ∑ s ∈ C, ∑ b ∈ C,
        R a r * S b s * B a s * B r b) =
      ∑ p ∈ A ×ˢ A, R p.1 p.2 * T p.1 p.2 := by
    rw [sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
    simp only [T, V, mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [Complex.norm_mul]
  have cs := sum_mul_sq_le_sq_mul_sq (A ×ˢ A)
    (fun p => ‖R p.1 p.2‖) (fun p => ‖T p.1 p.2‖)
  refine cs.trans ?_
  rw [sum_product, sum_product]
  exact mul_le_mul_of_nonneg_left ht
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

#print axioms fourEdge
end ProximityGap.PaleyWeakBlock
