/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Rigidity of projective evaluation blocks

Numerical and algebraic steps in the rational-map classification.
The construction of the linear series, descent on the fibre product
and the ramification argument are proved in the accompanying note.
-/

set_option autoImplicit false
namespace ProximityGap.ListProjectiveBlocks

/-- The seventh product space leaves at most eight extra dimensions
in the rational normal curve containing the series before projection. -/
theorem series_degree (r q : ℕ) (dim : 30 ≤ r) (full : r ≤ q + 1)
    (product : r + 6 * min q (2 * r - 3) ≤ 256) :
    29 ≤ q ∧ q ≤ 37 ∧ q + 1 - r ≤ 8 := by
  omega

/-- The simple preimages left after the exceptional sites and common
zeros force the degree window and a strict intersection surplus. -/
theorem grid_surplus (h g q d m ell : ℕ)
    (_hpos : 0 < h) (low : 29 ≤ q) (degree : g + q * d < 32 * h)
    (labels : m ≤ 264) (simple : 236 * h ≤ ell + g + 2 * d)
    (capacity : ell ≤ m * d) :
    h < 2*d ∧ d < 2*h ∧ 2*(256*h) + (3*m+8)*d < 6*ell := by
  have qd := Nat.mul_le_mul_right d low
  have md := Nat.mul_le_mul_right d labels
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- A dyadic degree in the resulting open interval is the fibre size. -/
theorem degree_pinned (a b : ℕ)
    (lo : 2 ^ a < 2 * 2 ^ b) (hi : 2 ^ b < 2 * 2 ^ a) : a = b := by
  have aux (i j : ℕ) (lt : 2^i < 2 * 2^j) : i ≤ j := by
    by_contra! h
    have hh : 2^(j+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hh
    omega
  exact Nat.le_antisymm (aux a b lo) (aux b a hi)

/-- The logarithmic derivative at a simple preimage. Denominators
have been cleared. The symbols represent the values and derivatives
of the factor multiplying the locator, the parameter, and the locator. -/
theorem derivative_cancel {K : Type*} [Field K] (a a' r' r'' l' l'' u : K)
    (ha : a ≠ 0) (hr : r' ≠ 0) (hl : l' ≠ 0)
    (chain : 2 * a' * r' * l' + a * r'' * l' + a * r' ^ 2 * l'' = u * (a * r' * l')) :
    (u - 2*a'/a - r''/r') / r' = l''/l' := by
  field_simp
  linear_combination -chain

/-- Two remaining branch indices in the dihedral case. -/
theorem branch_indices (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (sum : a + b = a * b) : a = 2 ∧ b = 2 := by
  have h := Nat.mul_le_mul_left a hb
  have h' := Nat.mul_le_mul_right b ha
  have he : a = b := by omega
  subst b
  constructor <;> nlinarith

#print axioms series_degree
#print axioms grid_surplus
#print axioms degree_pinned
#print axioms derivative_cancel
#print axioms branch_indices
end ProximityGap.ListProjectiveBlocks
