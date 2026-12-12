/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two character ranges at a deleted evaluation site

On overlapping grids an unordered anchor pair uses one point of its
own line. Charge both the mass removed and the squared clipped mass.
-/

namespace ProximityGap.PaleyDeletedCenter

/-- The combined charge increases with the ordered multiplicity. -/
theorem monotone (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (min a 120)^2 + 240*(a-min a 120) ≤
      (min b 120)^2 + 240*(b-min b 120) := by
  rcases le_total b 120 with h | h
  · rw [min_eq_left h, min_eq_left (hab.trans h)]
    nlinarith
  rw [min_eq_right h]
  rcases le_total a 120 with g | g
  · rw [min_eq_left g]
    nlinarith [mul_self_le_mul_self ha g]
  · rw [min_eq_right g]
    linarith

/-- Pay half the pair count on short lines. -/
theorem small (k : ℝ) (hk : 1 ≤ k) (ht : k ≤ 31) :
    k*(k-1)^2/60 ≤ k*(k-1)/2 := by
  linarith [mul_nonneg (mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hk))
    (sub_nonneg.mpr ht)]

/-- Extra charge for intermediate occupancies. -/
theorem middle (k : ℝ) :
    k*(k-1)^2/60 = k*(k-1)/2 + k*(k-1)*(k-31)/60 := by
  ring

/-- Extra charge for long lines. -/
theorem large (k : ℝ) :
    2*k*(k-1)-60*k = k*(k-1)/2 + 3*k*(k-41)/2 := by
  ring

/-- Two spectral ranges force a higher cost than the incidence bound. -/
theorem two_ranges (L : ℝ) :
    118.2 < 114*(0.885-L)^2+107*(0.599-L)^2+240*L := by
  linarith [sq_nonneg (221000*L-44983)]

/-- The worst case with both evaluation points in their retained grids. -/
theorem retained : (1 : ℝ) - (1-0.68^2)/17^2 < 0.9991^2 := by
  norm_num

#print axioms monotone
#print axioms small
#print axioms middle
#print axioms large
#print axioms two_ranges
#print axioms retained

end ProximityGap.PaleyDeletedCenter
