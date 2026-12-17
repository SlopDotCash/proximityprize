/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Complementary linear support classes

These lemmas certify cap exhaustion, the redundant odd-index terminal cap,
and the finite signed-window implication. Local rank, toric geometry and
MCA assembly remain written inputs.
-/
set_option autoImplicit false
namespace ProximityGap.LinearCombinedSections

/-- The combined grade is bounded by the index together with the last exponent. -/
theorem twice_combined (i j l : ℕ) :
    2 * (j + 2*l) ≤ (i + 2*j + 3*l) + l := by omega

/-- Exhaustion of the linear index-seven and index-eight combined classes. -/
theorem linear_eight_cap (i j l : ℕ) (hl : l ≤ 1)
    (hw : i + 2*j + 3*l ≤ 8) : j + 2*l ≤ 4 := by omega

/-- Exhaustion of the linear index-nine combined classes. -/
theorem linear_nine_cap (i j l : ℕ) (hl : l ≤ 1)
    (hw : i + 2*j + 3*l ≤ 9) : j + 2*l ≤ 5 := by omega

/-- Index five and last cap r already imply combined cap 3r. -/
theorem odd_seven_redundant (i j l r : ℕ) (hl : l ≤ r)
    (hw : i + 2*j + 3*l ≤ 5*r) : j + 2*l ≤ 3*r := by omega

/-- Index seven and last cap r already imply combined cap 4r. -/
theorem odd_nine_redundant (i j l r : ℕ) (hl : l ≤ r)
    (hw : i + 2*j + 3*l ≤ 7*r) : j + 2*l ≤ 4*r := by omega

/-- The sufficient signed comparison is affine in the weighted factor degree. -/
theorem signed_window_identity (E Np q i A D delta J Jp n K : ℚ) :
    E*((q-i)*A+i*D-i*delta)+Np*delta-D*(J-Jp)-n*K =
    E*((q-i)*A+i*D)-D*(J-Jp)-n*K+(Np-i*E)*delta := by ring

/-- Positivity at the lower endpoint with nonnegative slope covers the window. -/
theorem signed_window_positive (intercept slope lower delta : ℚ)
    (hs : 0 ≤ slope) (hl : lower ≤ delta)
    (hp : 0 < intercept+slope*lower) :
    0 < intercept+slope*delta := by nlinarith

/-- A separate positive marking check is needed at the upper endpoint. -/
theorem marking_window_positive (q i A D upper delta : ℚ)
    (hi : 0 ≤ i) (hu : delta ≤ upper)
    (hp : 0 < (q-i)*A+i*D-i*upper) :
    0 < (q-i)*A+i*D-i*delta := by nlinarith

/-- Mutually exclusive actual factor classes use a maximum of their prices. -/
theorem actual_class_price {m direct sectionFee : ℕ} (dense : Prop)
    (hd : dense → m ≤ sectionFee) (hc : ¬ dense → m ≤ direct) :
    m ≤ max direct sectionFee := by
  by_cases h : dense
  · exact le_trans (hd h) (le_max_right _ _)
  · exact le_trans (hc h) (le_max_left _ _)

/-- Any last-degree-three product below index eleven has index nine or ten. -/
theorem cubic_route (w a : ℕ) (hindex : 3*a ≤ w) (hw : w ≤ 10)
    (ha : 3 ≤ a) : a = 3 ∧ (w = 9 ∨ w = 10) := by omega

end ProximityGap.LinearCombinedSections
