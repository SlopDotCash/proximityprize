/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of images of rows with large responses

If every remaining copy passes a quadratic test with the same matrix,
the copies cannot all avoid labels of high degree. The argument permits
fractional incidences and arbitrary restrictions of the copies.
-/

namespace ProximityGap.PaleyResponseImages

open Finset

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)

noncomputable def overlap (w : κ → ι → ℝ) (x y : ι) : ℝ :=
  ∑ j ∈ J, w j x * w j y

/-- Sum the tests over the copies, keeping repetitions of ordered pairs. -/
theorem collect (w : κ → ι → ℝ) (A : ι → ι → ℝ) :
    (∑ j ∈ J, ∑ x ∈ I, ∑ y ∈ I, A x y * (w j x * w j y)) =
      ∑ x ∈ I, ∑ y ∈ I, A x y * overlap J w x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [overlap, mul_sum]

/-- The total pair mass is the second moment of the copy sizes. -/
theorem pair_mass (w : κ → ι → ℝ) :
    (∑ x ∈ I, ∑ y ∈ I, overlap J w x y) =
      ∑ j ∈ J, (∑ x ∈ I, w j x) ^ 2 := by
  have h := collect I J w (fun _ _ => 1)
  simpa only [one_mul, sq, sum_mul_sum] using h.symm

/-- The total squared size of low-degree copies is controlled by the
squared Frobenius norm of the test matrix and the maximum label degree. -/
theorem light_pairs (w : κ → ι → ℝ) (A : ι → ι → ℝ) (D a : ℝ)
    (ha : 0 ≤ a)
    (hw : ∀ j ∈ J, ∀ x ∈ I, 0 ≤ w j x ∧ w j x ≤ 1)
    (hd : ∀ x ∈ I, ∑ j ∈ J, w j x ≤ D)
    (ht : ∀ j ∈ J, a * (∑ x ∈ I, w j x) ^ 2 ≤
      ∑ x ∈ I, ∑ y ∈ I, A x y * (w j x * w j y)) :
    a ^ 2 * (∑ j ∈ J, (∑ x ∈ I, w j x) ^ 2) ≤
      (∑ x ∈ I, ∑ y ∈ I, A x y ^ 2) * D := by
  let T := ∑ j ∈ J, (∑ x ∈ I, w j x) ^ 2
  have hn : 0 ≤ T := by unfold T; positivity
  have hb : a * T ≤ ∑ x ∈ I, ∑ y ∈ I, A x y * overlap J w x y := by
    unfold T
    rw [← collect, mul_sum]
    exact sum_le_sum ht
  have he : (∑ x ∈ I, ∑ y ∈ I, overlap J w x y ^ 2) ≤ D * T := by
    change _ ≤ D * (∑ j ∈ J, (∑ x ∈ I, w j x) ^ 2)
    rw [← pair_mass, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    have h0 : 0 ≤ overlap J w x y :=
      sum_nonneg fun j hj => mul_nonneg (hw j hj x hx).1 (hw j hj y hy).1
    have h1 : overlap J w x y ≤ D := by
      refine le_trans (sum_le_sum ?_) (hd x hx)
      exact fun j hj => mul_le_of_le_one_right (hw j hj x hx).1 (hw j hj y hy).2
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 h0
  have hc := sum_mul_sq_le_sq_mul_sq (I ×ˢ I)
    (fun e => A e.1 e.2) (fun e => overlap J w e.1 e.2)
  simp only [sum_product] at hc
  have ht' := (pow_le_pow_left₀ (mul_nonneg ha hn) hb 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  change a ^ 2 * T ≤ _
  rcases hn.eq_or_lt with h | h
  · by_cases hI : I.Nonempty
    · obtain ⟨x, hx⟩ := hI
      have hD := (sum_nonneg fun j hj => (hw j hj x hx).1).trans (hd x hx)
      rw [← h, mul_zero]
      positivity
    · simp [not_nonempty_iff_eq_empty.mp hI, ← h]
  · apply le_of_mul_le_mul_right _ h
    rw [mul_pow, sq T, ← mul_assoc, ← mul_assoc] at ht'
    exact ht'

/-- In particular, a large mass of row images cannot have small degrees
everywhere. The size of a copy is its total weight. -/
theorem light_mass (w : κ → ι → ℝ) (A : ι → ι → ℝ) (D a : ℝ)
    (ha : 0 ≤ a)
    (hw : ∀ j ∈ J, ∀ x ∈ I, 0 ≤ w j x ∧ w j x ≤ 1)
    (hd : ∀ x ∈ I, ∑ j ∈ J, w j x ≤ D)
    (ht : ∀ j ∈ J, a * (∑ x ∈ I, w j x) ^ 2 ≤
      ∑ x ∈ I, ∑ y ∈ I, A x y * (w j x * w j y)) :
    a ^ 2 * (∑ j ∈ J, ∑ x ∈ I, w j x) ^ 2 ≤
      J.card * ((∑ x ∈ I, ∑ y ∈ I, A x y ^ 2) * D) := by
  have h := sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun j => ∑ x ∈ I, w j x)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (light_pairs I J w A D a ha hw hd ht) (by positivity)

#print axioms collect
#print axioms pair_mass
#print axioms light_pairs
#print axioms light_mass

end ProximityGap.PaleyResponseImages
