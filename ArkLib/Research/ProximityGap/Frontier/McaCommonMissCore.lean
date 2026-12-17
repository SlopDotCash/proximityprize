/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Recovering a common set of misses from two polynomial generators

The coordinate identity survives specialization, even if both coefficients
of the proposed rational function vanish. We also record the degree
accounting for a low parameter degree basis and a specialization defect.
-/
set_option autoImplicit false
namespace ProximityGap.McaCommonMissCore

/-- A two by two change of generators. -/
theorem adjugate {K : Type*} [CommRing K] (p q a b c d u v : K) :
    (p * a + q * c) * (d * u - b * v) + (p * b + q * d) * (a * v - c * u)
      = (a * d - b * c) * (p * u + q * v) := by
  ring

/-- Even at a zero of the common multiplier the unreduced locator
vanishes when the two columns give an invertible frame. -/
theorem fixed {K : Type*} [Field K] (p q a b c d u v l r g : K)
    (h : a * d - b * c ≠ 0)
    (hu : d * u - b * v = g * l) (hv : a * v - c * u = g * r)
    (matchAtSite : (p * a + q * c) * l + (p * b + q * d) * r = 0) :
    p * u + q * v = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left h
  rw [← adjugate, hu, hv]
  linear_combination g * matchAtSite

/-- A third chain extending through the relaxed shift window costs
at least the length of that window in addition to the first two. -/
theorem third {j g a b c : ℕ} (base : 2 * j + a + b + (j - g) ≤ c)
    (small : c < 3 * j) : a + b < g := by
  omega

/-- Once the first low-degree member has been chosen, the last degree
before the second independent member yields the joint allowance. -/
theorem joint {p q s a b g v : ℤ} (span : 2 * q - 2 * s + a + b ≤ v + g)
    (principal : v ≤ q - p) :
    p + q ≤ 2 * s - a - b + g ∧
      (q - s + a + b) + (p - s + a + b) ≤ a + b + g := by
  omega

/-- A rank increase away from the common roots forces corank in
the original parameter matrix. -/
theorem defect {c r j b h : ℕ} (cap : c < 3 * j)
    (persistent : 2 * j + b ≤ r)
    (special : r + j ≤ c + h) :
    b + 1 ≤ h := by
  omega

/-- A fixed set of matches, including all but at most g+d of the
stripped misses, leaves only a short residual grid. -/
theorem residual {a s t g d u : ℕ} (shared : s ≤ t + g + d)
    (restrict : u + t = a + s) : u ≤ a + g + d := by
  omega

end ProximityGap.McaCommonMissCore

#print axioms ProximityGap.McaCommonMissCore.adjugate
#print axioms ProximityGap.McaCommonMissCore.fixed
#print axioms ProximityGap.McaCommonMissCore.third
#print axioms ProximityGap.McaCommonMissCore.joint
#print axioms ProximityGap.McaCommonMissCore.defect
#print axioms ProximityGap.McaCommonMissCore.residual
