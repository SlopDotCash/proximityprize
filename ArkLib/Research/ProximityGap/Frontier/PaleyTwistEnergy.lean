/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficient energy of a Paley pencil test

This proves the comparison and deficit formulas for the main term of
[the polynomial twist estimate](../../../../docs/research/proximity-gap/paley-pencil-twists.md).
The character sum and exceptional direction estimates are separate.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyTwistEnergy
open Finset

variable {A B G : Type*}

/-- The box kernel uses unnormalized correlations of the columns. -/
def kernel (s : Finset B) (x : A → B → ℝ) (a b : A) : ℝ :=
  (∑ c ∈ s, x a c * x b c)^2

/-- Its quadratic form is an explicit sum of squares over ordered pairs. -/
theorem kernel_energy (t : Finset A) (s : Finset B) (x : A → B → ℝ) (w : A → ℝ) :
    ∑ a ∈ t, ∑ b ∈ t, kernel s x a b * (w a * w b) =
      ∑ c ∈ s, ∑ d ∈ s, (∑ a ∈ t, x a c * x a d * w a)^2 := by
  symm
  simp only [kernel, pow_two, sum_mul_sum]
  simp only [sum_mul]
  have exchange (z : B → B → A → ℝ) :
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, z i j k = ∑ k ∈ t, ∑ i ∈ s, ∑ j ∈ s, z i j k := by
    rw [sum_comm (s := t) (t := s)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [exchange]
  refine sum_congr rfl fun a _ => ?_
  rw [exchange]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  exact sum_congr rfl fun d _ => by ring

/-- Vector-valued tests have nonnegative score for the box kernel. -/
theorem nonneg (t : Finset A) (s : Finset B) (g : Finset G) (x : A → B → ℝ)
    (v : A → G → ℝ) :
    0 ≤ ∑ a ∈ t, ∑ b ∈ t, kernel s x a b * ∑ i ∈ g, v a i * v b i := by
  have h : 0 ≤ ∑ i ∈ g, ∑ a ∈ t, ∑ b ∈ t, kernel s x a b * (v a i * v b i) := by
    refine sum_nonneg fun i _ => ?_
    rw [kernel_energy t s x (fun a => v a i)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun a _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

/-- Pointwise loss is exactly the sum of the two norm deficits and the
squared distance between coefficient vectors, with a factor of two. -/
theorem deficit (g : Finset G) (v w : G → ℝ) :
    2 * (1 - ∑ i ∈ g, v i * w i) =
      (1 - ∑ i ∈ g, (v i)^2) + (1 - ∑ i ∈ g, (w i)^2) +
        ∑ i ∈ g, (v i - w i)^2 := by
  have h : (∑ i ∈ g, (v i - w i)^2) =
      (∑ i ∈ g, (v i)^2) + (∑ i ∈ g, (w i)^2) - 2 * ∑ i ∈ g, v i * w i := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

/-- Every collection of coefficient vectors in the unit ball scores at
most the original box. Half the weighted squared distance is lost. -/
theorem extremal (t : Finset A) (s : Finset B) (g : Finset G) (x : A → B → ℝ)
    (v : A → G → ℝ) (hv : ∀ a ∈ t, (∑ i ∈ g, (v a i)^2) ≤ 1) :
    ∑ a ∈ t, ∑ b ∈ t, kernel s x a b *
      ((∑ i ∈ g, v a i * v b i) + (∑ i ∈ g, (v a i - v b i)^2) / 2) ≤
    ∑ a ∈ t, ∑ b ∈ t, kernel s x a b := by
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  linarith only [hv a ha, hv b hb, deficit g (v a) (v b)]

#print axioms kernel_energy
#print axioms nonneg
#print axioms deficit
#print axioms extremal

end ProximityGap.PaleyTwistEnergy
