/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The sharp interaction of two high-jet caps

The degree-two source with no third jet and joint high-jet degree at most
one has no nonzero fourth-contact kernel, over any commutative ring.
Separate optimization of these two caps would incorrectly predict a
fourth-order pivot at `u²`. The simultaneous sharp order is three.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ProximityGap.ThirdJointCapBoundary
open Polynomial
variable {R : Type*} [CommRing R]

/-- Every quadratic on `u,v,w` with `w` degree at most one. -/
def form (a b c d e u v w : R) : R :=
  a*u^2+b*u*v+c*v^2+d*u*w+e*v*w

/-- The genuine third-contact chart; the source has no last-jet variable. -/
def chart (a b c d e V B C₀ E : R) : R[X] :=
  form (C a) (C b) (C c) (C d) (C e)
    (C V-X*C B+X^2*C C₀-X^3*C E) (C V) (X*C B)

private theorem axis_one (a b c d e : R) :
    chart a b c d e 1 1 0 0 =
      C (a+b+c)+C (-2*a-b+d+e)*X+C (a-d)*X^2 := by
  simp only [chart, form, map_add, map_sub, map_neg, map_mul, map_ofNat, map_zero, map_one]
  ring

private theorem axis_two (a b c d e : R) :
    chart a b c d e 1 0 1 0 =
      C (a+b+c)+C (2*a+b)*X^2+C a*X^4 := by
  simp only [chart, form, map_add, map_mul, map_ofNat, map_zero, map_one]
  ring

private theorem axis_three (a b c d e : R) :
    chart a b c d e 0 1 1 0 =
      C (a-d)*X^2+C (-2*a+d)*X^3+C a*X^4 := by
  simp only [chart, form, map_add, map_sub, map_neg, map_mul, map_ofNat, map_zero, map_one]
  ring

/-- Three specializations already exclude every fourth-order kernel. -/
theorem injective (a b c d e : R)
    (h₁ : X^4 ∣ chart a b c d e 1 1 0 0)
    (h₂ : X^4 ∣ chart a b c d e 1 0 1 0)
    (h₃ : X^4 ∣ chart a b c d e 0 1 1 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have z₀ := (X_pow_dvd_iff.mp h₁) 0 (by decide)
  have z₁ := (X_pow_dvd_iff.mp h₁) 1 (by decide)
  have z₂ := (X_pow_dvd_iff.mp h₁) 2 (by decide)
  have z₃ := (X_pow_dvd_iff.mp h₂) 2 (by decide)
  have z₄ := (X_pow_dvd_iff.mp h₃) 3 (by decide)
  simp only [axis_one, axis_two, axis_three, coeff_add, coeff_C_mul,
    coeff_X_pow, coeff_X, coeff_C] at z₀ z₁ z₂ z₃ z₄
  norm_num at z₀ z₁ z₂ z₃ z₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -z₂-z₄
  · linear_combination z₃+2*z₂+2*z₄
  · linear_combination z₀-z₃-z₂-z₄
  · linear_combination -2*z₂-z₄
  · linear_combination z₁+z₃+2*z₂+z₄

/-- Exact full-chart classification, with no cardinality or characteristic restriction. -/
theorem classification (a b c d e : R) :
    (∀ V B C₀ E, X^4 ∣ chart a b c d e V B C₀ E) ↔
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  constructor
  · intro h
    exact injective a b c d e (h 1 1 0 0) (h 1 0 1 0) (h 0 1 1 0)
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ V B C₀ E
    simp [chart,form]

/-- The allowed product has precisely the predicted three orders. -/
theorem sharp_chart (V B C₀ E : R) :
    chart 1 (-2) 1 1 (-1) V B C₀ E =
      X^3 * (-C B+X*C C₀-X^2*C E)*(C C₀-X*C E) := by
  simp only [chart, form, map_neg, map_ofNat, map_one]
  ring

theorem sharp_order [Nontrivial R] :
    X^3 ∣ chart (1 : R) (-2) 1 1 (-1) 0 1 1 0 ∧
      ¬ X^4 ∣ chart (1 : R) (-2) 1 1 (-1) 0 1 1 0 := by
  constructor
  · rw [sharp_chart, mul_assoc]
    exact dvd_mul_right _ _
  · intro h
    have hh := (X_pow_dvd_iff.mp h) 3 (by decide)
    rw [axis_three] at hh
    simp only [coeff_add, coeff_C_mul, coeff_X_pow] at hh
    norm_num at hh

#print axioms injective
#print axioms classification
#print axioms sharp_order
end ProximityGap.ThirdJointCapBoundary
