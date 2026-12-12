/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transferring a norm gap to uniform distinct labels

A flat law supported on a set supplies a part of the uniform measure.
Combine the resulting mixture bound with the complete Paley norm estimate.
-/

namespace ProximityGap.PaleyDistinctTransfer

/-- The residual mass of every label is nonnegative. -/
theorem residual (mass m s : ℝ) (hs : 0 < s) (h : mass * m ≤ 1) :
    0 ≤ 1 / s - m / s * mass := by
  rw [div_mul_eq_mul_div, mul_comm m mass]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h hs.le)

/-- Express the mean squared bound in terms of the joint good fraction. -/
theorem four_components (a b d : ℝ) :
    a*b*d^2 + a*(1-b) + (1-a)*b + (1-a)*(1-b) = 1-(1-d^2)*a*b := by
  ring

/-- Eliminate the unknown product s of the effective sizes. Here X is the
squared norm and w is the saving times the product of the two flatness scales. -/
theorem transfer (X s w p : ℝ) (hX : 0 ≤ X) (hu : X ≤ 1)
    (hfull : X*s ≤ p) (hmix : w ≤ (1-X)*s) : X*(p+w) ≤ p := by
  linarith [mul_le_mul_of_nonneg_left hmix hX,
    mul_le_mul_of_nonneg_left hfull (sub_nonneg.mpr hu)]

/-- The six-point sum with one odd root moved to infinity. -/
theorem infinity_bound (q : ℝ) (hq : 9 ≤ q) : (4*q+1)^2 ≤ 17*q^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q by linarith)]

/-- The finite partition estimate with the improved angular integral. -/
theorem recombination : (0.679 : ℝ)^2 + 2*0.0001 < (0.68 : ℝ)^2 := by
  norm_num

/-- Apply the size-free bound at either of the two named primes. -/
theorem named (d p : ℝ) (hp : 0 < p)
    (h : d^2 * (p + (1-0.68^2)*(0.99*(2^30)^2)^2) ≤ p)
    (hn : p = 365375409332725729550921208179070755120141565953 ∨
      p = 730750818665451459101842416358141509841924915201) :
    d < 1 - 1/2^41 := by
  by_contra! hd
  have ht : (1-1/2^41 : ℝ)^2 ≤ d^2 := by
    nlinarith [sq_nonneg (d-(1-1/2^41))]
  rcases hn with rfl | rfl <;> norm_num at h ht <;> linarith

#print axioms residual
#print axioms four_components
#print axioms transfer
#print axioms infinity_bound
#print axioms recombination
#print axioms named

end ProximityGap.PaleyDistinctTransfer
