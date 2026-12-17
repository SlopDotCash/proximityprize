/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Inversion of cubic graph interpolation constraints

The rich-quartet census uses equations saying that two cubic messages agree
at a specified nonzero evaluation point. Reversing every coefficient vector
identifies their solution space with the solution space on the inverse grid.
This is the algebraic bridge for the two-conjugate norm transfer in
`sixteen-rich-quartets.md`; the norm estimate and census remain external.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.CubicGraphInversion

variable {K V E : Type*} [Field K]

def evaluate (c : Fin 4 → K) (x : K) : K :=
  c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3

/-- Reverse the four coefficients at every graph vertex. -/
def reverse : (V → Fin 4 → K) ≃ₗ[K] (V → Fin 4 → K) where
  toFun c v i := c v i.rev
  invFun c v i := c v i.rev
  left_inv c := by funext v i; simp
  right_inv c := by funext v i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cubic reversal at an inverse evaluation point, without a degree-exactness assumption. -/
theorem evaluate_reverse (c : Fin 4 → K) (x : K) (hx : x ≠ 0) :
    x ^ 3 * evaluate (fun i => c i.rev) x⁻¹ = evaluate c x := by
  simp only [evaluate]
  norm_num [Fin.rev]
  field_simp
  ring

/-- Directed edges impose equality of the two cubic evaluations. Repeated edges
and repeated evaluation points are permitted. -/
def solutions (source target : E → V) (point : E → K) :
    Submodule K (V → Fin 4 → K) where
  carrier := {c | ∀ e, evaluate (c (source e)) (point e) =
    evaluate (c (target e)) (point e)}
  zero_mem' := by intro e; simp [evaluate]
  add_mem' := by
    intro c d hc hd e
    change evaluate (c (source e) + d (source e)) (point e) =
      evaluate (c (target e) + d (target e)) (point e)
    simp only [evaluate, Pi.add_apply] at *
    linear_combination hc e + hd e
  smul_mem' := by
    intro a c hc e
    change evaluate (a • c (source e)) (point e) =
      evaluate (a • c (target e)) (point e)
    simp only [evaluate, Pi.smul_apply, smul_eq_mul] at *
    linear_combination a * hc e

theorem reverse_mem_iff (source target : E → V) (point : E → K)
    (hn : ∀ e, point e ≠ 0) (c : V → Fin 4 → K) :
    reverse c ∈ solutions source target (fun e => (point e)⁻¹) ↔
      c ∈ solutions source target point := by
  change (∀ e, evaluate (fun i => c (source e) i.rev) (point e)⁻¹ =
      evaluate (fun i => c (target e) i.rev) (point e)⁻¹) ↔ _
  constructor
  · intro h e
    have hs := evaluate_reverse (c (source e)) (point e) (hn e)
    have ht := evaluate_reverse (c (target e)) (point e) (hn e)
    rw [← hs, ← ht, h e]
  · intro h e
    apply mul_left_cancel₀ (pow_ne_zero 3 (hn e))
    rw [evaluate_reverse _ _ (hn e), evaluate_reverse _ _ (hn e)]
    exact h e

/-- Inversion preserves the entire interpolation kernel, not merely its dimension. -/
def solutionEquiv (source target : E → V) (point : E → K)
    (hn : ∀ e, point e ≠ 0) :
    solutions source target point ≃ₗ[K]
      solutions source target (fun e => (point e)⁻¹) where
  toFun c := ⟨reverse c, (reverse_mem_iff source target point hn c).mpr c.property⟩
  invFun c := ⟨reverse c, by
    apply (reverse_mem_iff source target point hn (reverse c)).mp
    simp [reverse]⟩
  left_inv c := by apply Subtype.ext; funext v i; simp [reverse]
  right_inv c := by apply Subtype.ext; funext v i; simp [reverse]
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

/-- The equality holds for any finite graph of cubic agreement constraints. -/
theorem finrank_solutions_inverse (source target : E → V) (point : E → K)
    (hn : ∀ e, point e ≠ 0) :
    Module.finrank K (solutions source target point) =
      Module.finrank K (solutions source target (fun e => (point e)⁻¹)) :=
  (solutionEquiv source target point hn).finrank_eq

/-- Saturated triangle degrees force the three opposite edges to have equal sizes. -/
theorem saturated_opposite_edges (a b c d e f : ℕ)
    (h₀ : a + b + d = 6) (h₁ : a + c + e = 6) (h₂ : b + c + f = 6) (h₃ : d + e + f = 6) :
    a = f ∧ b = e ∧ c = d ∧ a + b + c = 6 := by omega

/-- These are the only sorted edge profiles once each cubic pair has at most three roots. -/
theorem saturated_profiles (a b c : ℕ) (ha : a ≤ 3) (hab : b ≤ a)
    (hbc : c ≤ b) (hs : a + b + c = 6) :
    (a = 3 ∧ b = 3 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by omega

#print axioms evaluate_reverse
#print axioms reverse_mem_iff
#print axioms solutionEquiv
#print axioms finrank_solutions_inverse
#print axioms saturated_opposite_edges
#print axioms saturated_profiles
end ProximityGap.CubicGraphInversion
