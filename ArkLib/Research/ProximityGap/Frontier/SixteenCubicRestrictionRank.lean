/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact minor ideals and two-mode restriction certificates

A Bezout combination of norm certificates excludes a common zero of all minors.
An invertible change of the two residual modes preserves both full joint cores
and projective classes of exterior sites. These are the algebraic bridges used
by the written characteristic reduction. No finite rank or matching census is
asserted by this module.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicRestrictionRank
open scoped BigOperators
variable {F : Type*} [Field F]

/-- A norm is a multiple of its algebraic integer. A nonzero Bezout combination
of such norms forces at least one corresponding minor to survive. -/
theorem norm_ideal_nonvanishing {ι : Type*} (s : Finset ι)
    (d q n a : ι → F) (g : F)
    (hn : ∀ i ∈ s, d i*q i = n i)
    (hb : ∑ i ∈ s, a i*n i = g) (hg : g ≠ 0) :
    ∃ i ∈ s, d i ≠ 0 := by
  by_contra h
  push_neg at h
  have hz : ∑ i ∈ s, a i*n i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← hn i hi, h i hi, zero_mul, mul_zero]
  exact hg (hb.symm.trans hz)

/-- All pairwise projective determinants scale by the same nonzero factor. -/
theorem residual_determinant (a b c d u v x y : F) :
    (a*u+b*v)*(c*x+d*y)-(c*u+d*v)*(a*x+b*y) =
      (a*d-b*c)*(u*y-v*x) := by ring

theorem residual_collinear_iff (a b c d u v x y : F) (hinv : a*d-b*c ≠ 0) :
    (a*u+b*v)*(c*x+d*y)-(c*u+d*v)*(a*x+b*y) = 0 ↔ u*y-v*x = 0 := by
  rw [residual_determinant, mul_eq_zero]
  exact or_iff_right hinv

/-- In particular no extra full-core sites appear after changing the basis. -/
theorem residual_zero_iff (a b c d u v : F) (hinv : a*d-b*c ≠ 0) :
    a*u+b*v = 0 ∧ c*u+d*v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hu : (a*d-b*c)*u = 0 := by linear_combination d*h₁-b*h₂
    have hv : (a*d-b*c)*v = 0 := by linear_combination a*h₂-c*h₁
    exact ⟨(mul_eq_zero.mp hu).resolve_left hinv, (mul_eq_zero.mp hv).resolve_left hinv⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- Coordinatewise full-core membership is invariant; this works at any width
once a scalar projection preserving the finite constraints has been selected. -/
theorem full_core_invariant {ι : Type*} (u v : ι → F) (a b c d : F)
    (hinv : a*d-b*c ≠ 0) (i : ι) :
    a*u i+b*v i = 0 ∧ c*u i+d*v i = 0 ↔ u i = 0 ∧ v i = 0 :=
  residual_zero_iff a b c d (u i) (v i) hinv

#print axioms norm_ideal_nonvanishing
#print axioms residual_determinant
#print axioms residual_collinear_iff
#print axioms residual_zero_iff
#print axioms full_core_invariant
end ProximityGap.SixteenCubicRestrictionRank
