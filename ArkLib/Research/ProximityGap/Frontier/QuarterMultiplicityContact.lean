/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Numerical implications of the two-order quarter-rate proof

The numerical rank data come from `probe_quarter_multiplicity.py`. The
local order estimates and intersection arguments supplying the hypotheses
are set out in `quarter-multiplicity.md`.
-/

set_option autoImplicit false
namespace ProximityGap.QuarterMultiplicityContact

/-- Two inequalities forced by failure of the two section tests. -/
structure Failed (a u b c E : ℚ) : Prop where
  ha : 0 ≤ a
  hu : 0 ≤ u
  hc : 0 ≤ c
  he : 0 ≤ E
  small : a ≤ u
  base : 107000 * 1073741824 + 1560000 * (u+c) + 1920000 * E ≤ 120000 * 1073741824
  tilt : 606000 * 1073741824 - 956000 * b + 2500000 * u +
    10000000 * a + 4030000 * E ≤ 120000 * 1073741824

variable {a u b c E : ℚ}

theorem Failed.complement (h : Failed a u b c E) :
    100 * (u+c) < 4 * 268435455 ∧ 100 * E < 3 * 268435455 := by
  constructor <;> linarith [h.base, h.he, h.hu, h.hc]

theorem Failed.sites (h : Failed a u b c E) :
    396 * 268435455 < 100 * (1073741824-u) ∧
    2 * 268435455 + 2 * (E+a) + 2*u < b := by
  constructor
  · linarith [h.complement.1, h.hc]
  · linarith [h.tilt, h.hu, h.he, h.ha]

theorem Failed.fourth (h : Failed a u b c E) :
    3 * 268435455 + E + a < 1073741824-u ∧
    268435455 + E + a < 485523202-u := by
  constructor <;> linarith [h.complement.1, h.complement.2, h.hc, h.small]

/-- Count only contacts six and seven for the graph discount. -/
theorem Failed.graph (h : Failed a u b c E) (r j : ℚ) (hr : 1 ≤ r)
    (hj : 5 * r * 268435455 / 2 < j + u + c) :
    120000 * 1073741824 + 10000 * r * 268435455 * 1073741824 / 1221780 <
      4000000 * j := by
  linarith [h.complement.1]

/-- Sites remaining after removing the horizontal content. -/
structure Window (D g t : ℚ) : Prop where
  pos : 0 < D
  allSites : 393 * D ≤ 100 * g
  high : 197 * D ≤ 100 * t

theorem Failed.window (h : Failed a u b c E) (z : ℚ) (hz : z ≤ E) :
    Window 268435455 (1073741824-u-z) (b-z) := by
  constructor
  · norm_num
  · linarith [h.complement.1, h.complement.2, h.hc]
  · linarith [h.sites.2, h.ha, h.hu, h.he]

variable {D g t : ℚ}

/-- Each exceptional site consumes one more order of the discriminant
of a quartic with residual weight at most `3D/200`. -/
theorem Window.regular (w : Window D g t) (j : ℚ)
    (hj : 3*g + j ≤ 12*D + 6*(3*D/200)) :
    167 * D ≤ 100 * (t-j) ∧ D + 3*D/100 < t-j := by
  constructor <;> linarith [w.pos, w.allSites, w.high]

/-- Splitting off a line forces too many orders for the remaining cubic. -/
theorem Window.line (w : Window D g t) :
    6*D + 4*(3*D/200) < 3*g - 5*(D + 3*D/200) := by
  linarith [w.pos, w.allSites]

/-- If two quadratics occur, each has many sites of second order. -/
theorem Window.quadratic (w : Window D g t) :
    16*D + 2*(3*D/100) + 8*(3*D/200) < 4*g + (g - (2*D + 2*(3*D/200))) := by
  linarith [w.pos, w.allSites]

theorem Window.first_intersection (w : Window D g t) :
    32*D + 4*(3*D/100) + 8*(3*D/200) < 9*g + t := by
  linarith [w.pos, w.allSites, w.high]

theorem Window.second_intersection (w : Window D g t) :
    16*D + 4*(3*D/100) + 4*(3*D/200) < 7*g + t - (12*D + 6*(3*D/200)) := by
  linarith [w.pos, w.allSites, w.high]

/-- Subtract the quartic order pair once at a common factor. -/
theorem local_subtraction (x y : ℕ) :
    2*x + y ≤ x*(x-1) + y*y + 2 := by
  have sq (a : ℕ) : a ≤ a*a := by
    cases a with
    | zero => decide
    | succ b => nlinarith
  have h₁ : 2*x ≤ x*(x-1) + 2 := by
    cases x with
    | zero => decide
    | succ z =>
      rw [Nat.succ_sub_one]
      have : z ≤ z*z := sq z
      nlinarith
  have h₂ : y ≤ y*y := sq y
  omega

/-- Pairing two order pairs with the smaller guaranteed order pair. -/
theorem pair_lower (x y r s : ℚ) (hx : 2 ≤ x) (hy : 3 ≤ x+y)
    (hs : 0 ≤ s) (hr : s ≤ r) : 2*r+s ≤ x*r+y*s := by
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hy) hs]

theorem budget :
    (154087741972353690189243326502508084000 : ℕ) + 214 * 2 ^ 28 + 2 ^ 30 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms Failed.complement
#print axioms Failed.sites
#print axioms Failed.fourth
#print axioms Failed.graph
#print axioms Failed.window
#print axioms Window.regular
#print axioms Window.line
#print axioms Window.quadratic
#print axioms Window.first_intersection
#print axioms Window.second_intersection
#print axioms local_subtraction
#print axioms pair_lower
#print axioms budget

end ProximityGap.QuarterMultiplicityContact
