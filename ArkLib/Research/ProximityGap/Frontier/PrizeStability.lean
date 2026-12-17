/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Reciprocal fibers of two proportional residues

The two residues of a size-129 rational presentation are
`alpha = s * r0` and `beta = (s + 1) * r1`. A constant path target
fixes `r1 ^ 2 / r0`. The multiplier parameters in one target fiber
are equal or reciprocal. The BLS finite line census and the list
application are in `docs/research/proximity-gap/pp26-stability.md`;
they are not asserted by this file.
-/

namespace ProximityGap.PrizeStability

variable {F : Type*} [Field F]

/-- Eliminating the two locator values produces a quadratic constraint. -/
theorem proportional_residue_equation (alpha beta s r0 r1 K : F)
    (h0 : alpha = s * r0) (h1 : beta = (s + 1) * r1)
    (hK : r1 ^ 2 = K * r0) :
    beta ^ 2 * s = K * alpha * (s + 1) ^ 2 := by
  rw [h0, h1, mul_pow, hK]
  ring

/-- Two roots of the residue quadratic are equal or have product one. -/
theorem residue_fiber_reciprocal (A B s t : F) (hA : A ≠ 0)
    (hs : A * (s + 1) ^ 2 = B * s)
    (ht : A * (t + 1) ^ 2 = B * t) :
    s = t ∨ s * t = 1 := by
  have h : A * ((s - t) * (s * t - 1)) = 0 := by
    calc
      A * ((s - t) * (s * t - 1)) =
          t * (A * (s + 1) ^ 2 - B * s) -
          s * (A * (t + 1) ^ 2 - B * t) := by ring
      _ = 0 := by rw [hs, ht]; ring
  have h' := (mul_eq_zero.mp h).resolve_left hA
  rcases mul_eq_zero.mp h' with hst | hst
  · exact Or.inl (sub_eq_zero.mp hst)
  · exact Or.inr (sub_eq_zero.mp hst)

/-- With vanishing first residue and nonzero constant locator value,
the proportionality parameter is uniquely zero. -/
theorem zero_residue_parameter (s r0 : F) (hr0 : r0 ≠ 0)
    (h : s * r0 = 0) : s = 0 :=
  (mul_eq_zero.mp h).resolve_right hr0

/-- Distinct slopes determine the first residue at their common point. -/
theorem residue_line_intersection (a b c d alpha beta : F)
    (h : a * alpha + b = beta) (h' : c * alpha + d = beta) :
    (a - c) * alpha = d - b := by
  calc
    (a - c) * alpha = (a * alpha + b) - (c * alpha + d) + (d - b) := by ring
    _ = d - b := by rw [h, h']; ring

#print axioms proportional_residue_equation
#print axioms residue_fiber_reciprocal
#print axioms zero_residue_parameter
#print axioms residue_line_intersection

end ProximityGap.PrizeStability
