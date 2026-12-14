/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! # The signed separant comparison and the two degree-six endpoints

Use integral numerators. The site prices and excess are in millionths,
and margins are in millionths times m B₀. The slope is n (N' - ι B₀).
The local inequalities, excess bound and affine dependence of the
unrounded mixed charge are inputs from the vertical tangent argument.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.McaVerticalBudget

/-- A single certificate can charge ordinary and exceptional sites together.
The signed prices can be negative and some local margins can be negative. -/
theorem aggregate {ι : Type*} (sites : Finset ι) (hne : sites.Nonempty)
    (margin price : ι → ℤ) (cost slope excess : ℤ)
    (hc : 0 ≤ cost) (hs : cost ≤ slope) (he : 0 ≤ excess)
    (hbudget : ∑ i ∈ sites, price i ≤ excess)
    (hlocal : ∀ i ∈ sites, 0 < margin i + cost * price i) :
    0 < (∑ i ∈ sites, margin i) + slope * excess := by
  have hp := sum_pos hlocal hne
  rw [sum_add_distrib, ← mul_sum] at hp
  have h := (mul_le_mul_of_nonneg_left hbudget hc).trans (mul_le_mul_of_nonneg_right hs he)
  exact lt_of_lt_of_le hp (add_le_add le_rfl h)

/-- Degree-six interpolation including the reciprocal chart correction. -/
theorem corrected :
    (1335000 : ℤ) * 731465906 * 23520985934534993823206750535 -
      536870911 * 24777256272436414318981778004694902 -
      1073741824 * 9002367890497255268414302403894581 +
      2 * 9264518407341827839063009227032500 =
        38970818148781300709031246463534 := by decide

def budget : ℤ := 154095187621958656428822154526901524485

/-- Four times the endpoint charge including one unit for the reserve.
The first and second variable coefficients are rounded up separately. -/
def bill (h y z : ℤ) : ℤ :=
  4 * 10^30 * (1 + 1080 * (1826-h) + 86*y + 35*z + 81*h + 2039*6 + 15487*3)
    + 536870916^3 * (22 * (169203000000 + h*288319) +
        5*(h-5)*(1818886+5*288319) + 14*(2*h-6)*610321)

theorem endpoint_slack :
    4*budget - bill 6 26722 162751 = 4*66010816786490941178495475276192437 ∧
    4*budget - bill 631 19307 118834 = 4*1904451687611154607572967533796402437 := by
  decide

/-- Interpolate bounds on the original charge, in any integral units.
The supplied comparison is against the line joining the two rounded bounds. -/
theorem all_heights {h u v : ℤ} (hl : 6 ≤ h) (_hh : h ≤ 631) (hv : 0 < v)
    (hsec : 625 * (4*u) ≤
      (631-h) * (v * bill 6 26722 162751) + (h-6) * (v * bill 631 19307 118834)) :
    u < v * budget := by
  have H : bill 631 19307 118834 ≤ bill 6 26722 162751 := by decide
  have U : bill 6 26722 162751 < 4 * budget := by decide
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hv.le)
    (sub_nonneg.mpr hl)
  have h'' := hsec.trans (add_le_add le_rfl h')
  rw [← add_mul, show (631-h)+(h-6) = 625 by ring] at h''
  have hx := mul_lt_mul_of_pos_left U hv
  rw [show v * (4 * budget) = 4 * (v * budget) by ring] at hx
  omega

#print axioms aggregate
#print axioms corrected
#print axioms endpoint_slack
#print axioms all_heights

end ProximityGap.McaVerticalBudget
