/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Components of the curve of completing pairs

The coefficients controlling interpolation occur as residues at prescribed
poles. A factor is detected by which pairwise intersections lie on it.
Its complementary factor has nonzero value on these intersections.

The plane-curve applications are in the corresponding research note.
-/

set_option autoImplicit false

namespace ProximityGap.ListPoleComponents
open Finset

/-- The subtraction of the two multiples and addition of their overlap
in the degree n part of the polynomial ring in three variables. -/
theorem dimension_count (n a b : ℤ) :
    (n + 2) * (n + 1) - (n - a + 2) * (n - a + 1) -
    (n - b + 2) * (n - b + 1) + (n - a - b + 2) * (n - a - b + 1) =
      2 * (a * b) := by
  ring

/-- The intersections of a small factor with the pole lines outnumber
the common points of two distinct irreducible factors of its degree. -/
theorem determines_factor (v r edges : ℕ) (degree : 2 * r < v)
    (pos : 0 < r) (regular : 2 * edges = v * r) : r * r < edges := by
  have := Nat.mul_lt_mul_of_pos_right degree pos
  nlinarith

/-- An upper bound on the points outside the fixed vertices of two
curves of degrees j+1 and j-1. -/
theorem away_from_vertices (j fixed moving : ℕ)
    (vertices : 2 * fixed = j * (j - 1))
    (bound : fixed + moving ≤ (j + 1) * (j - 1)) :
    2 * moving ≤ (j - 1) * (j + 2) := by
  nlinarith

variable {K : Type*} [Field K]

/-- Agreement at the intersection of the restrictions of two complementary
factors. The terms p and q account for the fixed products on the two lines. -/
theorem edge_ratio (c d c' d' p q h h' : K)
    (np : p ≠ 0) (nq : q ≠ 0)
    (left : c * p = h) (right : d * q = h)
    (left' : c' * p = h') (right' : d' * q = h') :
    c * d' = c' * d ∧ h' * c = h * c' := by
  have diff : (c * d' - c' * d) * (p * q) = 0 := by
    calc
      _ = c * p * (d' * q) - c' * p * (d * q) := by ring
      _ = 0 := by rw [left, right, left', right']; ring
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right (mul_ne_zero np nq))
  · rw [← left', ← left]
    ring

/-- The same ratio on every edge is enough to glue scaled restrictions.
At a nonedge both complementary restrictions have value zero. -/
theorem glue {ι : Type*} (edge : ι → ι → Prop) (v : ι → ι → K)
    (agree : ∀ i j, v i j = v j i)
    (zero : ∀ i j, ¬edge i j → v i j = 0)
    (s : ι → K) (matchEdge : ∀ i j, edge i j → s i = s j)
    (i j : ι) : s i * v i j = s j * v j i := by
  rw [← agree i j]
  by_cases hit : edge i j
  · rw [matchEdge i j hit]
  · simp [zero i j hit]

/-- A ratio of evaluations at two labels determines the pair sum once
the product is known, except at the product of those two labels. -/
theorem recover_pair_sum (a b t s s' : K) (ab : a ≠ b) (reg : t ≠ a * b)
    (eq : (a ^ 2 - a * s + t) * (b ^ 2 - b * s' + t) =
      (a ^ 2 - a * s' + t) * (b ^ 2 - b * s + t)) : s = s' := by
  have vanish : (a - b) * (t - a * b) * (s - s') = 0 := by
    linear_combination -eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr reg)))

/-- Divided differences convert a pair of roots to a reciprocal quadratic. -/
theorem difference (x y a : K) (hx : x ≠ a) (hy : y ≠ a) :
    (x - a)⁻¹ - (y - a)⁻¹ = -(x - y) / ((a - x) * (a - y)) := by
  have ha := sub_ne_zero.mpr hx
  have hb := sub_ne_zero.mpr hy
  have hc := sub_ne_zero.mpr (Ne.symm hx)
  have hd := sub_ne_zero.mpr (Ne.symm hy)
  field_simp
  ring

#print axioms dimension_count
#print axioms determines_factor
#print axioms away_from_vertices
#print axioms edge_ratio
#print axioms glue
#print axioms recover_pair_sum
#print axioms difference

end ProximityGap.ListPoleComponents
