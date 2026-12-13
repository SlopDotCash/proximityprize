/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! # Integer prices for all three survivor cases in mca-four-caps.md

Use the affine mixed and boundary coefficients in units of 1/216.
We retain the exact maximum in the low case, the two exceptional
boundaries, the exit, and the rescaled cost of the regular survivor.
The geometric estimates giving these coefficients remain written inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaFourCapsPrice

def K : ℤ := 536870912
def A : ℤ := 731465952

/-- The numerator of the two-dimensional charge with denominator A². -/
def charge : ℤ := 3*(K*1073741824)^2 + 2*(K*1073741824)*A + A^2

def den : ℤ := 216*A^2

/-- The graph and its two boundaries, multiplied by the common denominator. -/
def fee (offset mixed boundary : ℤ) : ℤ :=
  (K+offset)^3*A^2*mixed + 2*charge*boundary

def index33 (h : ℤ) : ℤ :=
  fee 4 (210012753674-90354288*h) (65145162250-27373500*h)

def index29 (h : ℤ) : ℤ :=
  fee 4 (212100438554-94223904*h) (67584568594-29260404*h)

/-- Replacement has the greater height and jet entries throughout the interval. -/
theorem dominance {h : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) :
    fee 4 1178156892 437627868 ≤ fee 4 1302929364 461800500 ∧
    fee 4 (28566756288-13191696*h) (10722130704-4774248*h) ≤
      fee 4 (32744329128-14541840*h) (11746211400-5027400*h) := by
  unfold fee charge K A
  ring_nf
  omega

/-- Eight times the rescaled survivor cost. -/
def survivor (h : ℤ) : ℤ :=
  (K+4)^3 * (54*(138552000000+h*260891) +
    10*(h-6)*(1645853+6*260891) + 35*(2*h-7)*552260)

/-- Reserve, pooled factors, and singular exit on the survivor. -/
def low (h : ℤ) : ℤ :=
  den*10^30 + (1851-h)*fee 4 1302929364 461800500 +
    85*fee 4 (32744329128-14541840*h) (11746211400-5027400*h) +
    35*max (index33 h) (index29 h) +
    (4*K^3*A^2+2*charge)*(28033578*h+711487944*7+5404323987*3)

def high34 (h : ℤ) : ℤ :=
  den*475*10^30 + fee 16 (12970166688864-5894738712*h) (4441137304520-1985799324*h)

def high35 (h : ℤ) : ℤ :=
  den*475*10^30 + fee 16 (13104302881320-5968931742*h) (4496628699652-2014915512*h)

/-- The maximum switches from the index-29 body to the index-33 body. -/
theorem crossover (h : ℤ) :
    index29 h ≤ index33 h ↔ 540 ≤ h := by
  unfold index29 index33 fee charge K A
  ring_nf
  omega

/-- Direct price bound with no assumed interpolation of endpoint totals. -/
theorem total {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631)
    (cost : 8*den*M ≤ den*survivor h + 8*low h ∨
            8*den*M ≤ den*survivor h + 8*high34 h ∨
            8*den*M ≤ den*survivor h + 8*high35 h) :
    M ≤ 154082834792844099867618288503616112020 := by
  unfold low high34 high35 at cost
  rcases le_total (index33 h) (index29 h) with h₁ | h₂
  · rw [max_eq_right h₁] at cost
    unfold survivor index29 fee charge den K A at cost
    ring_nf at cost
    omega
  · rw [max_eq_left h₂] at cost
    unfold survivor index33 fee charge den K A at cost
    ring_nf at cost
    omega

#print axioms dominance
#print axioms crossover
#print axioms total

end ProximityGap.McaFourCapsPrice
