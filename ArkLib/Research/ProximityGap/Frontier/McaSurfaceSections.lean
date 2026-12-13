/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counting disjoint degree-one components

The intersection estimates come from the surface argument in
`mca-surface-sections.md`. These lemmas eliminate the physical
ramification degree from those estimates, and check the numerical
hypotheses for a large rectangle of evaluation monomials.
-/

set_option autoImplicit false
namespace ProximityGap.McaSurfaceSections

/-- At a branch point of intersection multiplicity j, the strict
fractional bound saves at least one integral intersection. -/
theorem collision (r j m : ℕ) (hj : 0 < j)
    (frac : r * m + j ≤ r * j) : m + 1 ≤ j := by
  by_contra! h
  have := Nat.mul_le_mul_left r (show j ≤ m by omega)
  omega

/-- Hodge index on hR minus the sum of the rational components.
T is the square of that divisor. The upper bound on L comes from
the discriminant of the reduced horizontal branch divisor. -/
theorem eliminate (r h U V v L T N : ℤ) (hr : 0 ≤ r) (hh : 0 < h) (hu : 0 < U)
    (jac : -(2 * h + 1) * L ≤ T)
    (hodge : r * T ≤ 2 * h * U * (h * V - N))
    (disc : L ≤ 2 * U * v) :
    h * N ≤ h ^ 2 * V + r * (2 * h + 1) * v := by
  have h₁ := mul_le_mul_of_nonneg_left jac hr
  have h₂ := mul_le_mul_of_nonneg_left disc
    (show 0 ≤ r * (2 * h + 1) from mul_nonneg hr (by omega))
  apply le_of_mul_le_mul_left _ (show 0 < 2 * U by omega)
  linarith only [h₁, h₂, hodge]

/-- Discarded challenge fibers also use the first discriminant.
This permits one bound for all specializations. -/
theorem includeSpecial (r h V v N e D : ℤ)
    (hr : 1 ≤ r) (hh : 0 < h) (he : 0 ≤ e)
    (hV : V ≤ D) (hv : v + e ≤ D)
    (bound : h * N ≤ h ^ 2 * V + r * (2 * h + 1) * v) :
    h * (N + e) ≤ (h ^ 2 + r * (2 * h + 1)) * D := by
  have hc : h ≤ r * (2 * h + 1) := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hV (sq_nonneg h)
  have h₂ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ r * (2 * h + 1) from mul_nonneg (by omega) (by omega))
  have h₃ := mul_le_mul_of_nonneg_right hc he
  linarith only [bound, h₁, h₂, h₃]

/-- Degree of a maximal-minor replacement is small enough for
the separability estimates in the surface argument. -/
theorem characteristic :
    (2 : ℕ) * 6168 * (536870911 * 6168 * (10 ^ 30 + 1) * 6169) <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  norm_num

/-- The integer choice h = 79 suffices for b = 6168. -/
theorem rectangle :
    (79 : ℕ) * 6168 * (2 ^ 30 + 192) +
      (79 * 192 + 2 * 6167 * (79 ^ 2 + 6168 * (2 * 79 + 1))) * 10 ^ 30 <
      79 * 154095187621958656428822154526901524485 := by
  norm_num

end ProximityGap.McaSurfaceSections

#print axioms ProximityGap.McaSurfaceSections.collision
#print axioms ProximityGap.McaSurfaceSections.eliminate
#print axioms ProximityGap.McaSurfaceSections.includeSpecial
#print axioms ProximityGap.McaSurfaceSections.characteristic
#print axioms ProximityGap.McaSurfaceSections.rectangle
