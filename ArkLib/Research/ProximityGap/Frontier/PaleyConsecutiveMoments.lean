/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous tests of two Paley moments

Two nearly orthogonal functions are tested against the same indicator.
The remaining inequalities handle the transition at the square root.
-/

namespace ProximityGap.PaleyConsecutiveMoments

open Finset

/-- The cost of two possibly correlated responses to one target. Scaling
the two functions before applying the inequality is permitted. -/
theorem joint {ι : Type*} [Fintype ι] (f g h : ι → ℝ) :
    2 * (∑ i, f i * h i) + 2 * (∑ i, g i * h i) ≤
      (∑ i, h i ^ 2) + (∑ i, f i ^ 2) + (∑ i, g i ^ 2) + 2 * (∑ i, f i * g i) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [sq_nonneg (h i - f i - g i)]

/-- Lower bound on one step in the normalized elementary symmetric recurrence.
Here A and B are its two coefficients, f is the signed mean, and e is the loss. -/
theorem recurrence (A B f e u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : f ≤ A) (hB : 2*B ≤ e*f^2) (hef : 0 ≤ e*f)
    (hprev : f*u ≤ 2*v) (heq : w = A*v-B*u) :
    (1-e)*f*v ≤ w := by
  linarith [mul_le_mul_of_nonneg_right hA hv, mul_le_mul_of_nonneg_right hB hu,
    mul_le_mul_of_nonneg_left hprev hef]

/-- A nonnegative trial vector may use the two lower bounds simultaneously. -/
theorem project (a b x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y)
    (h : 2*a*x + 2*b*y ≤ 1 + a^2 + b^2 + z) : a^2 + b^2 ≤ 1 + z := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Numerical consequence on the first transition curve. -/
theorem first_transition (z : ℝ) (h : z^2 + z^4/2 ≤ 1) : z < 0.8556 := by
  by_contra! hz
  have h₂ : (0.8556 : ℝ)^2 ≤ z^2 := by nlinarith
  have h₄ := mul_self_le_mul_self (sq_nonneg (0.8556 : ℝ)) h₂
  nlinarith

/-- Difference of the quartic costs on the negative side. -/
theorem factored (x a r : ℝ) :
    (x+a)*(x^2*((1-x)^2+r)-a^2*((1-a)^2+r)) =
      (x-a)*((x+a-x^2-a*x-a^2)^2 + (r*(x+a)^2-(a*x)^2)) := by
  ring

/-- Above the truncation threshold the quartic cost cannot fall below
its value there, including for a negative response. -/
theorem plateau (x : ℝ) (hx : 3/20 ≤ x) :
    (3/20 : ℝ)^2*((1-3/20)^2+(3/23)^2) ≤ x^2*((1-x)^2+(3/23)^2) := by
  rcases le_total x 1 with h | h
  · have h₁ : (3/20)*x ≤ (3/23)*(x+3/20) := by linarith
    have h₂ := mul_self_le_mul_self (show 0 ≤ (3/20)*x by linarith) h₁
    have h₃ : 0 ≤ (3/23)^2*(x+3/20)^2-((3/20)*x)^2 := by nlinarith
    have h₄ := mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg (sq_nonneg (x+3/20-x^2-(3/20)*x-(3/20)^2)) h₃)
    rw [← factored] at h₄
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₄ (by linarith))
  · have h₁ := mul_nonneg (sq_nonneg x) (sq_nonneg (1-x))
    nlinarith [sq_nonneg (x-1)]

/-- Compare the constant in the square-root estimate to the integrated bound. -/
theorem square_root :
    let t : ℝ := 3/2
    let u : ℝ := 1/10
    let r : ℝ := (3/23)^2
    let z : ℝ := 0.3973
    10*(1+r) + 4*t + 2*t^2 -
      10*((1+r)*u - (3/2)*t*u^2 + (2/3)*t^2*u^3) + 50*u^2*((1-t*u)^2+r) <
      50*z^2*((1+t*z)^2+r) := by
  norm_num

#print axioms joint
#print axioms recurrence
#print axioms project
#print axioms first_transition
#print axioms factored
#print axioms plateau
#print axioms square_root

end ProximityGap.PaleyConsecutiveMoments
