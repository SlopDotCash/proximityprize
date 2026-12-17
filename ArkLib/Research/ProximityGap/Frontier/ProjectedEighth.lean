/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Projected first-round charges at rate one eighth

See `docs/research/proximity-gap/projected-eighth.md`. This file verifies
the embedding chamber, reservation, polarization and selected numerical
consequences. The geometric intersection estimate and complete enumeration
remain separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.ProjectedEighth

/-- Rounding down the reserved height enlarges only the embedding.
The unrounded budget still pays for the actual factors. -/
theorem rounded_body (s d w : ℕ) (hs : s ≤ 560) (hd : d ≤ 32) (hw : w ≤ 7) :
    let a := 3500 - s + s % 20
    let b := 160 - d
    let c := 64 - w
    3500 - s ≤ a ∧ a = 3500 - 20 * (s / 20) ∧
    2940 ≤ a ∧ a ≤ 3500 ∧ 128 ≤ b ∧ b ≤ 160 ∧ 57 ≤ c ∧ c ≤ 64 := by
  dsimp
  omega

/-- The base slices of all four projected polytopes lie in the same closed chamber.
The final two inequalities avoid division by three and two at rational vertices. -/
theorem slice_chamber (a b c : ℕ) (ha : 2940 ≤ a) (ha' : a ≤ 3500)
    (hb : 128 ≤ b) (hb' : b ≤ 160) (hc : 57 ≤ c) (hc' : c ≤ 64) :
    let ch := fun (h d w : ℕ) => h ≥ d ∧ d ≥ w
    ch a b (c+1) ∧ ch (a-1) (b-1) (c-3) ∧ ch (a-1) (b-1) (c-2) ∧
    ch (a-2) (b-2) (c-6) ∧ ch (a-2) (b-2) (c-5) ∧ ch (a-3) (b-3) (c-9) ∧
    ch (3*a-4) (3*b-4) (3*c-10) ∧ ch a b (c+1) ∧
    7*a < 2^27 ∧ 2^27*(a-1) ≥ 2^30 - 321974000 + 1 := by
  dsimp
  omega

/-- Polarizing a cubic recovers its symmetric trilinear coefficient.
Apply to the three linear factors in each cubic monomial. -/
theorem polarize (a b c d e f g h i : ℚ) :
    (a+d+g)*(b+e+h)*(c+f+i) - (a+d)*(b+e)*(c+f) -
      (a+g)*(b+h)*(c+i) - (d+g)*(e+h)*(f+i) + a*b*c + d*e*f + g*h*i =
    a*e*i + a*h*f + d*b*i + d*h*c + g*b*f + g*e*c := by ring

/-- At any nonnegative entry price, all three removals fit the common
allowance once the first coordinatewise unit price dominates. -/
theorem reserve (x y z a b c budget s : ℚ) (hx : 0 ≤ x)
    (hy : y ≤ x) (hz : z ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a + b + c + s ≤ budget) :
    x*a + y*b + z*c ≤ x*(budget-s) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) hb, mul_nonneg (sub_nonneg.mpr hz) hc,
    mul_nonneg hx (sub_nonneg.mpr ht)]

/-- At survivor (219,11,6), charge the remaining triple (3281,149,58)
at the three projected unit prices. This is the regular part before rounding. -/
def residual219 : ℚ :=
  3281 * 204164643561913682550107212608568 +
  149 * 5012526908512169290614310668204840 +
  58 * (91881627213013952526671673815019584 / 3)

/-- The projected unit prices plus the exceptional reserve give the new
prefix after rounding, and adding the direct price gives the total. -/
theorem charged219 :
    residual219 = 9579326493039665296792259243664834176 / 3 ∧
    3193108831013221765597419747888278058 < residual219 ∧
    residual219 ≤ 3193108831013221765597419747888278059 ∧
    (3193108831013221765597419747888278059 : ℕ) +
      4204382468346562046300941975648339194 + 146066134226431248100825344209679410000 =
      153463625525791031912723705933216027253 := by norm_num [residual219]

/-- At the same survivor the old full price exceeded the BLS integer budget.
The projected one fits, moving the lower endpoint of the signed test. -/
theorem direct_switch :
    (153463625525791031912723705933216027253 : ℕ) ≤
      154095187621958656428822154526901524485 ∧
    (154095187621958656428822154526901524485 : ℕ) <
      155281866643328810264118736717708257354 := by norm_num

/-- Budget slack for the largest case of the written finite certificate. -/
theorem peak :
    (154094955054698631125512224343712488797 : ℕ) + 232567260025303309930183189035688 =
      52435875175126190479447740508185965837690552500527637822603658699938581184513 /
        2^128 := by norm_num

/-- One thousand extra safe integer radii relative to the retained cascade. -/
theorem threshold :
    (2 : ℕ)^30 - 321974000 + 1 = 751767825 ∧
    (751767825 : ℕ) - 751766825 = 1000 := by norm_num

#print axioms rounded_body
#print axioms slice_chamber
#print axioms polarize
#print axioms reserve
#print axioms charged219
#print axioms direct_switch
#print axioms peak
#print axioms threshold

end ProximityGap.ProjectedEighth
