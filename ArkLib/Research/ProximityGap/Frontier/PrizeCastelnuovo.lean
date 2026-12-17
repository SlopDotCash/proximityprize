/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three node pairs obstruct a quadratic rational pencil

The pairs are `(0,1)`, `(2,3)`, `(4,6)`. Over a field in which `84` is
nonzero, two coefficient vectors of degree at most two whose evaluation
determinants vanish on these pairs have all their coefficient minors zero.
Consequently they cannot define a nonconstant rational function.

This file checks the algebraic obstruction, not the generic-hyperplane
argument, the polynomial-space rank computations, or a list threshold.
-/

namespace ProximityGap.PrizeCastelnuovo

/-- The three pair equations have determinant `84`, including the last pair's spacing. -/
theorem node_pair_linear_kernel {K : Type*} [Field K] (h84 : (84 : K) ≠ 0)
    (w₀ w₁ w₂ : K) (h₀ : w₀ + w₁ = 0)
    (h₁ : w₀ + 5 * w₁ + 6 * w₂ = 0)
    (h₂ : 2 * (w₀ + 10 * w₁ + 24 * w₂) = 0) :
    w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0 := by
  have e₀ : (84 : K) * w₀ = 0 := by
    linear_combination 120 * h₀ - 48 * h₁ + 6 * h₂
  have e₁ : (84 : K) * w₁ = 0 := by
    linear_combination -36 * h₀ + 48 * h₁ - 6 * h₂
  have e₂ : (84 : K) * w₂ = 0 := by
    linear_combination 10 * h₀ - 18 * h₁ + 4 * h₂
  exact ⟨(mul_eq_zero.mp e₀).resolve_left h84,
    (mul_eq_zero.mp e₁).resolve_left h84, (mul_eq_zero.mp e₂).resolve_left h84⟩

/-- Evaluation of a coefficient vector of degree at most two. -/
def quadratic {K : Type*} [CommRing K] (a₀ a₁ a₂ x : K) : K :=
  a₀ + a₁ * x + a₂ * x ^ 2

/-- Three identified pairs force proportional quadratic coefficient vectors. -/
theorem three_pairs_force_coefficient_minors {K : Type*} [Field K]
    (h84 : (84 : K) ≠ 0) (a₀ a₁ a₂ b₀ b₁ b₂ : K)
    (h₀ : quadratic a₀ a₁ a₂ 0 * quadratic b₀ b₁ b₂ 1 -
      quadratic a₀ a₁ a₂ 1 * quadratic b₀ b₁ b₂ 0 = 0)
    (h₁ : quadratic a₀ a₁ a₂ 2 * quadratic b₀ b₁ b₂ 3 -
      quadratic a₀ a₁ a₂ 3 * quadratic b₀ b₁ b₂ 2 = 0)
    (h₂ : quadratic a₀ a₁ a₂ 4 * quadratic b₀ b₁ b₂ 6 -
      quadratic a₀ a₁ a₂ 6 * quadratic b₀ b₁ b₂ 4 = 0) :
    a₀ * b₁ - a₁ * b₀ = 0 ∧ a₀ * b₂ - a₂ * b₀ = 0 ∧
      a₁ * b₂ - a₂ * b₁ = 0 := by
  apply node_pair_linear_kernel h84
  · dsimp [quadratic] at h₀
    linear_combination h₀
  · dsimp [quadratic] at h₁
    linear_combination h₁
  · dsimp [quadratic] at h₂
    linear_combination h₂

/-- Once the coefficient minors vanish, every evaluation determinant vanishes. -/
theorem zero_minors_force_all_pairs {K : Type*} [CommRing K]
    (a₀ a₁ a₂ b₀ b₁ b₂ x y : K)
    (h₀ : a₀ * b₁ - a₁ * b₀ = 0) (h₁ : a₀ * b₂ - a₂ * b₀ = 0)
    (h₂ : a₁ * b₂ - a₂ * b₁ = 0) :
    quadratic a₀ a₁ a₂ x * quadratic b₀ b₁ b₂ y -
      quadratic a₀ a₁ a₂ y * quadratic b₀ b₁ b₂ x = 0 := by
  dsimp [quadratic]
  linear_combination (y - x) * h₀ + (y ^ 2 - x ^ 2) * h₁ +
    (x * y ^ 2 - x ^ 2 * y) * h₂

#print axioms node_pair_linear_kernel
#print axioms three_pairs_force_coefficient_minors
#print axioms zero_minors_force_all_pairs

end ProximityGap.PrizeCastelnuovo
