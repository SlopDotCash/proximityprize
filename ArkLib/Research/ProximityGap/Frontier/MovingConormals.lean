/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith

/-!
# Excluding a moving space from the simultaneous interpolation kernel

The three inputs in `Fits` are the degree bound after division, its
strengthening from the conormal frame, and the multiplicity average.
See `moving-conormals.md` for their written derivation.
-/

namespace ProximityGap.MovingConormals

/-- Here e counts normal factors and y counts the remaining factors.
P/Q bounds the conditional inclusion probability in the locator family. -/
def Fits (a b c h t R A P Q m e y : ℤ) : Prop :=
  b * m < c * (e + y) ∧
  b * m + h * t * e < c * (e + y) + h * R * y ∧
  a * (P * e + Q * y) ≤ P * A * m

/-- An explicit positive combination eliminates both unknown orders.
No restriction on the characteristic relative to m is needed. -/
theorem eliminateOrders {a b c h t R A P Q m e y : ℤ}
    (m0 : 0 ≤ m) (h0 : 0 ≤ h)
    (w1 : 0 < a * (h * (t * Q + R * P) - c * (Q - P)))
    (w2 : 0 ≤ a * c * (Q - P)) (w3 : 0 ≤ c * h * (t + R))
    (budget : c * (t + R) * P * A ≤ a * (t * Q + R * P) * b) :
    ¬ Fits a b c h t R A P Q m e y := by
  rintro ⟨h₁,h₂,h₃⟩
  have u := mul_lt_mul_of_pos_left h₁ w1
  have v := mul_le_mul_of_nonneg_left h₂.le w2
  have w := mul_le_mul_of_nonneg_left h₃ w3
  have z := mul_le_mul_of_nonneg_left budget (mul_nonneg h0 m0)
  linarith only [u,v,w,z]

/-- Substitute the message and fibre dimensions of the degree-nine construction. -/
def Profile (h r R A P Q m e y : ℤ) : Prop :=
  Fits (8 * h - 1 - r) (10 * h - 1 - A) (2 * h + r) h 9 R A P Q m e y

/-- Order 77, rate one quarter. -/
theorem quarter (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Profile 33554432 77 86 278924872 9 31 m e y := by
  unfold Profile
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Order 107, rate one eighth. -/
theorem eighth (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Profile 16777216 107 120 142635478 9 63 m e y := by
  unfold Profile
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Order 244, rate one sixteenth. -/
theorem sixteenth (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Profile 8388608 244 274 71305195 9 127 m e y := by
  unfold Profile
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Moving secants give another instance after scaling both strict
inequalities by the number M of distinct tangent hyperplanes. -/
def Secants (h d r K M A P Q m e y : ℤ) : Prop :=
  Fits (d * h - 1 - r) (M * ((d + 2) * h - 1 - A)) (M * (2 * h + r)) h
    (M - 1) ((K - 1) * M + 1) A P Q m e y

/-- Exclude the order-51 secant profile at cutoff 549465825. -/
theorem halfPhase (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Secants 33554432 16 51 3 729 549465825 280767162931 500000000000 m e y := by
  unfold Secants
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exclude the order-51 secant profile at cutoff 549738713. -/
theorem halfMean (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Secants 33554432 16 51 3 729 549738713 277505434811 500000000000 m e y := by
  unfold Secants
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exclude the order-90 secant profile at cutoff 279412135. -/
theorem quarterSecants (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Secants 33554432 8 90 10 59049 279412135 9 31 m e y := by
  unfold Secants
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exclude the order-126 secant profile at cutoff 142784326. -/
theorem eighthSecants (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Secants 16777216 8 126 14 16384 142784326 9 63 m e y := by
  unfold Secants
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exclude the order-279 secant profile at cutoff 71350026. -/
theorem sixteenthSecants (m e y : ℤ) (hm : 0 ≤ m) :
    ¬ Secants 8388608 8 279 31 32768 71350026 9 127 m e y := by
  unfold Secants
  exact eliminateOrders hm (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms eliminateOrders
#print axioms quarter
#print axioms eighth
#print axioms sixteenth
#print axioms halfPhase
#print axioms halfMean
#print axioms quarterSecants
#print axioms eighthSecants
#print axioms sixteenthSecants

end ProximityGap.MovingConormals
