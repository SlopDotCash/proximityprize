/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Aggregating the mixed resultant and discriminant charges

The two local rank comparisons supply the hypotheses `base` and `tilt`.
The order sums come from `QuarterSylvesterOrders` and the geometric argument
in `quarter-sylvester.md`. The constants below include the larger reserve of
`quarter-multiplicity.md` for joint degree one.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterCoupledContact

/-- Counts at orders at most three, at most five, at least seven, and
at least eight. The last parameter is the weighted degree above `11D`. -/
structure Failed (a u b c E : ℚ) : Prop where
  ha : 0 ≤ a
  hu : 0 ≤ u
  hc : 0 ≤ c
  he : 0 ≤ E
  base : 1840000 * u + 1700000 * c + 9000000 * a + 2200000 * E ≤ 120000 * 1073741824
  tilt : 894000 * 1073741824 - 1718000 * b - 32000 * c +
    3490000 * u + 12500000 * a + 6050000 * E ≤ 120000 * 1073741824

variable {a u b c E : ℚ}

theorem Failed.low (h : Failed a u b c E) : u + c < 76000000 ∧ u + E + a < 70100000 := by
  constructor
  · linarith [h.base, h.hu, h.ha, h.he]
  · linarith [h.base, h.ha, h.he, h.hc]

theorem Failed.high (h : Failed a u b c E) :
    179 / 100 * 268435455 + 2 * u + 7 * a + 7 / 2 * E < b := by
  linarith [h.tilt, h.low.1, h.hu, h.he, h.ha]

/-- The cubic branch has one discriminant order on each retained site
and two additional orders on each high site. -/
theorem Failed.cubic (h : Failed a u b c E) :
    6 * 268435455 + 4 * (E + a) < 1073741824 - u + 2 * b := by
  linarith [h.high, h.hu, h.ha, h.he]

/-- In either degree, a product with two positive vertical degrees
has enough high sites to compare their two normalized traces. -/
theorem Failed.split (h : Failed a u b c E) :
    268435455 + (E + a) < b - (E + a) ∧
    268435455 + (E + a) < 485523202 - u - (E + a) := by
  constructor
  · linarith [h.high, h.hu, h.ha, h.he]
  · linarith [h.low.2, h.hu, h.he]

theorem Failed.resultant (h : Failed a u b c E) :
    56 * 268435455 + 15 * E < 12 * (1073741824 - u) + 6 * b := by
  linarith [h.high, h.he, h.ha]

/-- An identically nonzero slope discrepancy cannot vanish at all the
sites where the small order gives a double constraint. -/
theorem Failed.slope (h : Failed a u b c E) (j : ℚ)
    (hj : 8 * (1073741824 - u) + 4 * b + 3 * j ≤ 42 * 268435455 + 12 * E) :
    2 * E < 1073741824 - u - j := by
  linarith [h.high, h.ha, h.low.2, h.hu, h.he]

/-- After the slope has been identified, the more expensive exceptional
sites still leave enough marked zeros for a polynomial identity. -/
theorem Failed.intercept (h : Failed a u b c E) (j : ℚ)
    (hj : 8 * (1073741824 - u) + 4 * b + 7 * j ≤ 42 * 268435455 + 12 * E) :
    268435455 + E < 485523202 - u - j := by
  linarith [h.high, h.ha, h.low.2, h.hu, h.he]

theorem Failed.second (h : Failed a u b c E) :
    3 * (8 * 268435455 + E) * 1073741824 <
      4 * 268435455 * (6 * (1073741824 - u) + b) := by
  linarith [h.high, h.low.2, h.ha, h.he]

/-- Retain order three on the sites of contact four or five. -/
theorem Failed.third (h : Failed a u b c E) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * 1073741824 - 13 * u - 3 * a + 3 * b) := by
  linarith [h.high, h.low.2, h.ha, h.he]

theorem net (r j : ℚ) (hr : 1 ≤ r) (hj : 5 / 8 * r * 1073741824 < j) :
    120000 * 1073741824 + 10000 * r * 268435455 * 1073741824 / 1231150 <
      3800000 * j := by
  linarith

theorem budget :
    (154094609464419317820567042773927745555 : ℕ) + 214 * 2 ^ 28 + 2 ^ 30 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms Failed.low
#print axioms Failed.high
#print axioms Failed.cubic
#print axioms Failed.split
#print axioms Failed.resultant
#print axioms Failed.slope
#print axioms Failed.intercept
#print axioms Failed.second
#print axioms Failed.third
#print axioms net
#print axioms budget

end ProximityGap.QuarterCoupledContact
