/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Residual after averaging over an auxiliary column

Averaging the product of two partially expanded signs over a uniform
auxiliary site preserves the quadratic component. The projection
identity is valid even for complex coefficients. For real residuals
we give the sharp pointwise estimate in terms of their second moments.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyAuxiliaryColumn

variable {G : Type*} [CommGroup G] [Fintype G]

def flip (x : G) : G ≃ G where
  toFun z := x / z
  invFun z := x / z
  left_inv z := div_div_cancel x z
  right_inv z := div_div_cancel x z

/-- The coefficient functions may be chosen separately for each x. -/
theorem project {R : Type*} [CommRing R] (χ f g : G → R)
    (mult : ∀ u v, χ (u * v) = χ u * χ v) (sq : ∀ u, χ u * χ u = 1)
    (hf : ∑ u, f u * χ u = 0) (hg : ∑ u, g u * χ u = 0)
    (a b : R) (x : G) :
    (∑ u, (a * χ u + f u) * (b * χ (x / u) + g (x / u))) =
      (Fintype.card G : R) * (a * b * χ x) + ∑ u, f u * g (x / u) := by
  have hx (u : G) : χ u * χ (x / u) = χ x := by
    rw [← mult, mul_div_cancel]
  have hu (u : G) : χ (x / u) = χ x * χ u := by
    rw [← hx u, mul_right_comm, sq, one_mul]
  have hv (u : G) : χ u = χ x * χ (x / u) := by
    rw [← hx u, mul_assoc, sq, mul_one]
  have hz : (∑ u, g (x / u) * χ (x / u)) = 0 := by
    rw [← hg]
    exact Fintype.sum_equiv (flip x) _ _ fun _ => rfl
  have step (u : G) :
      (a * χ u + f u) * (b * χ (x / u) + g (x / u)) =
        a * b * χ x + b * χ x * (f u * χ u) +
          a * χ x * (g (x / u) * χ (x / u)) + f u * g (x / u) := by
    calc
      _ = a * b * (χ u * χ (x / u)) + b * f u * χ (x / u) +
        a * g (x / u) * χ u + f u * g (x / u) := by ring
      _ = _ := by
        rw [hx, show b * f u * χ (x / u) = b * f u * (χ x * χ u) by rw [hu],
          show a * g (x / u) * χ u = a * g (x / u) * (χ x * χ (x / u)) by
            exact congrArg (a * g (x / u) * ·) (hv u)]
        ring
  simp only [step, sum_add_distrib, ← mul_sum, hf, hz, mul_zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul]
  ring

theorem residual (f g : G → ℝ) (x : G) :
    (∑ u, f u * g (x / u)) ^ 2 ≤ (∑ u, f u ^ 2) * (∑ u, g u ^ 2) := by
  have h : (∑ u, g (x / u) ^ 2) = ∑ u, g u ^ 2 :=
    Fintype.sum_equiv (flip x) _ _ fun _ => rfl
  have c := sum_mul_sq_le_sq_mul_sq univ f (fun u => g (x / u))
  rwa [h] at c

#print axioms project
#print axioms residual
end ProximityGap.PaleyAuxiliaryColumn
