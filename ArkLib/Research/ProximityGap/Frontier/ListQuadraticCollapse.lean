/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Pair costs for a quadratic transformation of a scalar list

The quantity on the right of each local comparison is affine
in the number of marked rows, so summation uses only the list
parameters. The three cases are the unramified split, a split
after positive common order, and a common half-order.
-/

set_option autoImplicit false
namespace ProximityGap.ListQuadraticCollapse

/-- Ordered pairs of distinct rows retained in two classes. -/
theorem pairs (a b : ℚ) :
    (a+b)^2/2 - (a+b) ≤ a*(a-1)+b*(b-1) := by
  nlinarith [sq_nonneg (a-b)]

/-- The lower support for the local ordered-pair count, divided by m. -/
def price (m r α w : ℚ) : ℚ :=
  (m-1)*w/2 + m*(2*r*α - r^2*(1+w/2)) - α

theorem plain (m r α : ℚ) (hm : 0 ≤ m) :
    price m r α 0 ≤ m*α^2-α := by
  unfold price
  linarith only [mul_nonneg hm (sq_nonneg (α-r))]

theorem split (m r α w : ℚ) (hm : 0 ≤ m) (hw : 0 ≤ w) (hl : 1 ≤ m * r ^ 2) :
    price m r α w ≤ (m/2-1)*w + m*α^2-α := by
  unfold price
  linarith only [mul_nonneg hm (sq_nonneg (α-r)),
    mul_nonneg hw (sub_nonneg.mpr hl)]

theorem ramified (m r α w c : ℚ) (hm : 0 ≤ m)
    (hc : 1 ≤ c) (hw : 2 * c ≤ w) (hl : 1 ≤ m * r ^ 2) :
    price m r α w ≤ (m-1)*c+(m/2-1)*(w-2*c)+m*α^2/2-α := by
  unfold price
  have h₂ : 0 ≤ w-2 := by linarith
  linarith only [hc, mul_nonneg hm (sq_nonneg (α-2*r)),
    mul_nonneg h₂ (sub_nonneg.mpr hl)]

theorem odd_order (m r α w : ℚ) (hm : 0 ≤ m)
    (hw : 1 ≤ w) (hm' : 1 ≤ m) (hu : r ≤ 1 / 3)
    (ha : 0 ≤ α) (hb : α ≤ 1) :
    price m r α w ≤ (m-1)*(w+1)/2 := by
  unfold price
  by_cases h : 0 ≤ 2*m*r-1
  · linarith only [mul_nonneg h (sub_nonneg.mpr hb),
      mul_nonneg hm (sq_nonneg (1/3-r)),
      mul_nonneg hm (sq_nonneg (1-3*r)),
      mul_nonneg (mul_nonneg hm (sq_nonneg r)) (sub_nonneg.mpr hw),
      mul_nonneg hm (sub_nonneg.mpr hu)]
  · have hneg : 2*m*r-1 ≤ 0 := le_of_not_ge h
    have extra := sub_nonneg.mpr hm'
    linarith only [extra, mul_nonpos_of_nonpos_of_nonneg hneg ha,
      mul_nonneg (mul_nonneg hm (sq_nonneg r)) (by linarith : 0 ≤ 1+w/2)]

/-- At the eighth-rate moving-line threshold at most eighteen rows
can satisfy the necessary pair estimate for a denominator large
enough to lower a quadratic to message degree. -/
theorem nineteen (m k D h : ℚ) (hm : 19 ≤ m) (hk : 0 < k)
    (deg : D < k) (large : 2 * D - k < h)
    (cost : (m - 1) * D ≥ (m - 1) * h / 2 +
      m * (2 * (1 / 4) * (9 * k / 4) - (1 / 4) ^ 2 * (8 * k + h / 2)) - 9 * k / 4) :
    False := by
  have a : 0 < 15*m-16 := by linarith
  nlinarith only [cost, mul_pos a (sub_pos.mpr large),
    mul_pos (show 0 < m by linarith) (sub_pos.mpr deg),
    mul_nonneg (sub_nonneg.mpr hm) hk.le, hk]

#print axioms pairs
#print axioms plain
#print axioms split
#print axioms ramified
#print axioms odd_order
#print axioms nineteen

end ProximityGap.ListQuadraticCollapse
