/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! # Direct integer prices for the paired MCA removal

The mixed graph and boundary coefficients are supplied in units of
1/216. This verifies the common-zero and exit allowances, the maxima
of the vectors and the four affine endpoint comparisons. Geometry and
the evaluation of the mixed coefficients remain written inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaPairedRemovalPrice

def K : ℤ := 536870912
def A : ℤ := 731465951

def charge : ℤ := 3*(K*1073741824)^2 + 2*(K*1073741824)*A + A^2
def den : ℤ := 216*A^2

def fee (offset mixed boundary : ℤ) : ℤ :=
  (K+offset)^3*A^2*mixed + 2*charge*boundary

def fixed (v : ℤ) : ℤ := (4*K^3*A^2+2*charge)*v

/-- Small-chain open degree and large-embedding boundary degree.
The single exit is paid separately for indices 34 and 35. -/
theorem common_exit :
    4*K^3*A^2*1730251800 + 2*charge*768931142400 < den*5000*10^30 ∧
    fixed 165294675 < den*474*10^30 := by decide

def height29 : ℤ := fee 4 1178156892 437627868
def height33 : ℤ := fee 4 1201066950 425748750
def jet29 (h : ℤ) : ℤ := fee 4 (28566756288-13191696*h) (10722130704-4774248*h)
def jet33 (h : ℤ) : ℤ := fee 4 (30716890488-13393800*h) (11045286000-4630500*h)
def index29 (h : ℤ) : ℤ := fee 4 (212100438554-94223904*h) (67584568594-29260404*h)
def index33 (h : ℤ) : ℤ := fee 4 (197296621877-83321760*h) (61300280125-25247250*h)

/-- The fixed columns are exit, exit plus Early, exit plus Middle, and order two. -/
theorem fixed_max :
    max (max 28033578 (28033578+93346176)) (max (28033578+80480148) 37324800) =
      (121379754 : ℤ) ∧
    max (max 711487944 (711487944+2665841472)) (max (711487944+4392294732) 911865600) =
      (5103782676 : ℤ) ∧
    max (max 5404323987 (5404323987+19053293840))
      (max (5404323987+25697779912) 2877033600) = (31102103899 : ℤ) := by decide

/-- Only the jet coordinate of the low envelope changes source. -/
theorem dominance {h : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) :
    fixed 121379754 ≤ height29 ∧ height29 ≤ height33 ∧
    fixed 5103782676 ≤ jet33 h ∧ jet29 h ≤ jet33 h ∧
    fixed 31102103899 ≤ index33 h ∧ index33 h ≤ index29 h ∧
    (jet29 h ≤ fixed 5103782676 ↔ 618 ≤ h) := by
  unfold height29 height33 jet29 jet33 index29 index33 fixed fee charge K A
  ring_nf
  omega

/-- Eight times the regular survivor payment. -/
def survivor (h : ℤ) : ℤ :=
  (K+4)^3 * (54*(139126000000+h*261323) +
    10*(h-6)*(1648578+6*261323) + 35*(2*h-7)*553175)

def exitFee (h : ℤ) : ℤ := fixed (28033578*h+711487944*7+5404323987*3)

def low (h : ℤ) : ℤ :=
  den*10^30 + (1851-h)*height29 + 85*max (jet29 h) (fixed 5103782676) +
    35*index29 h + exitFee h

/-- The replacement leaves at most five units of index. -/
def middle (h : ℤ) : ℤ :=
  den*5001*10^30 + (1851-h)*height33 + 85*jet33 h +
    35*index33 h + 5*(index29 h-index33 h) + exitFee h

def high34 (h : ℤ) : ℤ :=
  den*5475*10^30 + fee 16 (12105392324004-5416522650*h) (4160792256860-1830828450*h)

def high35 (h : ℤ) : ℤ :=
  den*5475*10^30 + fee 16 (12227067413577-5483813967*h) (4212197975425-1857684900*h)

def paid (h M cost : ℤ) : Prop := 8*den*M ≤ den*survivor h + 8*cost

theorem low_bound {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) (hb : paid h M (low h)) :
    624*M ≤ (631-h)*153977206215193605328825105258697212972 +
      (h-7)*152561579707646988414289499907992216346 := by
  unfold paid low at hb
  rcases le_total (jet29 h) (fixed 5103782676) with h₁ | h₂
  · rw [max_eq_right h₁] at hb
    unfold height29 index29 exitFee fixed survivor fee den charge K A at hb
    ring_nf at hb
    omega
  · rw [max_eq_left h₂] at hb
    unfold height29 jet29 index29 exitFee fixed survivor fee den charge K A at hb
    ring_nf at hb
    omega

theorem middle_bound {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) (hb : paid h M (middle h)) :
    624*M ≤ (631-h)*153826791900547349133676764510782664299 +
      (h-7)*152528959022020590852256803817249151379 := by
  unfold paid middle height33 jet33 index33 index29 exitFee fixed survivor fee den charge K A at hb
  ring_nf at hb
  omega

theorem high34_bound {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) (hb : paid h M (high34 h)) :
    624*M ≤ (631-h)*153974543309815792687219102153532595028 +
      (h-7)*152579102786519819558808215135627090682 := by
  unfold paid high34 survivor fee den charge K A at hb
  ring_nf at hb
  omega

theorem high35_bound {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631) (hb : paid h M (high35 h)) :
    624*M ≤ (631-h)*154061373959004801130073777609356655017 +
      (h-7)*152635851932648624003606601619896097686 := by
  unfold paid high35 survivor fee den charge K A at hb
  ring_nf at hb
  omega

theorem total {h M : ℤ} (lo : 7 ≤ h) (hi : h ≤ 631)
    (cost : paid h M (low h) ∨ paid h M (middle h) ∨
      paid h M (high34 h) ∨ paid h M (high35 h)) :
    M ≤ 154061373959004801130073777609356655017 := by
  rcases cost with a | b | c | d
  · have := low_bound lo hi a
    omega
  · have := middle_bound lo hi b
    omega
  · have := high34_bound lo hi c
    omega
  · have := high35_bound lo hi d
    omega

theorem error_count : (2^30 + 1 - 731465951 : ℕ) = 342275874 := by decide

#print axioms common_exit
#print axioms fixed_max
#print axioms dominance
#print axioms low_bound
#print axioms middle_bound
#print axioms high34_bound
#print axioms high35_bound
#print axioms total
#print axioms error_count

end ProximityGap.McaPairedRemovalPrice
