/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Concentration bounds for relative affine maps

A left translate permutes slopes and permutes the intercepts inside each
slope. Mixing these translates preserves a bound on every slope mass and
a bound on every conditional intercept probability. The two bounds apply
again to the law of relative maps, even if it is no longer uniform.
-/

namespace ProximityGap.PaleyRelativeWeights

open Finset

variable {I S T : Type*} [Fintype I] [Fintype T]

noncomputable def mass (f : S → T → ℝ) (a : S) : ℝ := ∑ b, f a b

noncomputable def mix (w : I → ℝ) (σ : I → Equiv.Perm S) (τ : I → S → Equiv.Perm T)
    (f : S → T → ℝ) (a : S) (b : T) : ℝ := ∑ i, w i * f (σ i a) (τ i a b)

variable (w : I → ℝ) (σ : I → Equiv.Perm S) (τ : I → S → Equiv.Perm T) (f : S → T → ℝ)

/-- The intercept permutations disappear after summing along a slope. -/
theorem mix_mass (a : S) :
    mass (mix w σ τ f) a = ∑ i, w i * mass f (σ i a) := by
  unfold mass mix
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg (w i * ·) (Equiv.sum_comp (τ i a) (f (σ i a)))

theorem total [Fintype S] (hw : ∑ i, w i = 1) :
    ∑ a, mass (mix w σ τ f) a = ∑ a, mass f a := by
  simp_rw [mix_mass]
  rw [sum_comm]
  simp_rw [← mul_sum, fun i => Equiv.sum_comp (σ i) (mass f)]
  rw [← sum_mul, hw, one_mul]

theorem slope_bound (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (M : ℝ) (hf : ∀ a, mass f a ≤ M) (a : S) :
    mass (mix w σ τ f) a ≤ M := by
  rw [mix_mass]
  calc
    _ ≤ ∑ i, w i * M := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hf _) (hw i)
    _ = _ := by rw [← sum_mul, ht, one_mul]

/-- The bound is relative to the new slope mass, including when this mass is zero. -/
theorem conditional_bound (hw : ∀ i, 0 ≤ w i)
    (V : ℝ) (hf : ∀ a b, V * f a b ≤ mass f a) (a : S) (b : T) :
    V * mix w σ τ f a b ≤ mass (mix w σ τ f) a := by
  rw [mix_mass, mix, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf _ _) (hw i)

#print axioms mix_mass
#print axioms total
#print axioms slope_bound
#print axioms conditional_bound

end ProximityGap.PaleyRelativeWeights
