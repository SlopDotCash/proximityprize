/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Retained cascade: adaptive heights and the numerical threshold

The endpoint lemmas check the algebra used when an auxiliary's scalar
height is an affine function of the actual factor height.
The geometric MCA theorem and local-rank formula remain written inputs.
-/
set_option autoImplicit false
namespace ProximityGap.RetainedCascade

/-- Positivity of an affine signed comparison is certified at two endpoints. -/
theorem affine_positive (a b lo hi x : ℚ) (hl : lo ≤ x) (hu : x ≤ hi)
    (hp : 0 < a * lo + b) (hq : 0 < a * hi + b) : 0 < a * x + b := by
  by_cases ha : 0 ≤ a
  · nlinarith
  · nlinarith

/-- Composing an affine population with an affine auxiliary height preserves affinity. -/
theorem height_substitution (a b c d scale offset h : ℚ) :
    (a * (scale*h+offset) + b) - (c * (scale*h+offset-h) + d) =
    (a*scale-c*(scale-1))*h + (a-c)*offset+b-d := by ring

/-- The signed determinant expression is affine once its four counts are affine. -/
theorem signed_affine (n D M delta a0 a1 b0 b1 c0 c1 r0 r1 h : ℚ) :
    (a1*h+a0)*M + (b1*h+b0)*delta - D*(c1*h+c0) - n*(r1*h+r0) =
    (a1*M+b1*delta-D*c1-n*r1)*h + (a0*M+b0*delta-D*c0-n*r0) := by ring

/-- A monomial with third exponent at most one and index six has positive degree at least three. -/
theorem linear_index_six_min_degree (i j l : ℕ) (hl : l ≤ 1)
    (hw : i+2*j+3*l=6) : 3 ≤ i+j+l := by omega

/-- The two combined-degree-three support types at index at most six. -/
theorem combined_three_types (i j l : ℕ) (hl : l ≤ 1)
    (hw : i+2*j+3*l ≤ 6) (hz : j+2*l=3) :
    (j=3 ∧ l=0) ∨ (j=1 ∧ l=1) := by omega

/-- The exact peak of the finite certificate fits the BLS scalar budget. -/
theorem bill_bound :
    154080443274017216218772353249116625279 + 14744347941440210049801277784899206 =
    (52435875175126190479447740508185965837690552500527637822603658699938581184513 : ℕ) /
      2^128 := by norm_num

/-- Convert the signed interpolation target to the first possible failure. -/
theorem first_possible_failure :
    (2:ℕ)^30 - 321975000 + 1 = 751766825 ∧ 751766825 - 751741825 = (25000:ℕ) := by
  norm_num

end ProximityGap.RetainedCascade
#print axioms ProximityGap.RetainedCascade.affine_positive
#print axioms ProximityGap.RetainedCascade.height_substitution
#print axioms ProximityGap.RetainedCascade.signed_affine
#print axioms ProximityGap.RetainedCascade.combined_three_types
#print axioms ProximityGap.RetainedCascade.bill_bound
#print axioms ProximityGap.RetainedCascade.first_possible_failure
