/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A common value on the last fiber

A reciprocal pair fixes the first derivative of its quadratic locator
at the center. Products keep the identity, and the folded value at that
center is a fixed multiple of the scalar.
-/

namespace ProximityGap.PaleyReciprocalFiber

open Polynomial

variable {F : Type*} [Field F]

def balanced (z : F) (t : ℕ) (P : F[X]) : Prop :=
  2*z*eval z (derivative P) = (t : F)*eval z P

theorem pair {x y z : F} (h : x * y = z ^ 2) :
    balanced z 2 ((X - C x) * (X - C y)) := by
  simp [balanced, derivative_mul]
  linear_combination -2*h

theorem singleton (z : F) : balanced z 1 (X + C z) := by
  simp [balanced]
  ring

theorem combine {z : F} {t u : ℕ} {P Q : F[X]}
    (h : balanced z t P) (k : balanced z u Q) : balanced z (t+u) (P*Q) := by
  unfold balanced at *
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, Nat.cast_add]
  linear_combination eval z Q * h + eval z P * k

theorem paired_product {ι : Type*} (S : Finset ι) (x y : ι → F) (z : F)
    (h : ∀ i ∈ S, x i * y i = z ^ 2) :
    balanced z (2*S.card) (∏ i ∈ S, (X - C (x i)) * (X - C (y i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [balanced]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      show 2*(S.card+1) = 2+2*S.card by ring]
    exact combine (pair (h i (by simp)))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem reference (z : F) (t : ℕ) : balanced z t (X^t+C (z^t)) := by
  cases t with
  | zero => simp [balanced]
  | succ t =>
    simp only [balanced, map_add, derivative_X_pow_succ, derivative_C, add_zero,
      eval_mul, eval_pow, eval_X, eval_C, eval_add, Nat.cast_succ]
    rw [pow_succ]
    ring

/-- The value of a folded witness at the pole, with no division by two. -/
theorem at_pole {z a : F} (hz : z ≠ 0) {t : ℕ} {L Q : F[X]}
    (h : balanced z t L) (hQ : X * ((X - C z) * Q - C a) = X ^ t + C (z ^ t) - L) :
    2*z*eval z Q = (2-(t : F))*a := by
  have k := reference z t
  have h₁ : balanced z t (X * ((X - C z) * Q - C a)) := by
    rw [hQ]
    unfold balanced at *
    rw [map_sub, eval_sub, eval_sub]
    linear_combination k - h
  simp [balanced, derivative_mul] at h₁
  apply mul_left_cancel₀ hz
  linear_combination h₁

#print axioms pair
#print axioms singleton
#print axioms combine
#print axioms paired_product
#print axioms reference
#print axioms at_pole

end ProximityGap.PaleyReciprocalFiber
