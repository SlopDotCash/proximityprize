/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponents for short character polynomials

The input is a four-term large-value estimate. These are comparisons in
logarithmic coordinates. The analytic estimate and its application are
written in the companion note.
-/

set_option autoImplicit false
namespace ProximityGap.DyadicCharacterExponents

/-- The high-conductor split bounds the square length from below.
Here a is the exponent of M, b that of the conductor q. -/
theorem large {a b : ℝ} (ha : 13/5 < a) (hb : b ≤ a)
    (hc : 3*(a-1)/2 ≤ b) :
    2*b/3 ≤ 2*(b-a+1) ∧ 12*(b-a+1)/5 ≤ b := by
  constructor <;> linarith

/-- For a shell of scale 2^j K, each of the last three terms has
exponent at most 6j + 24k/5 in addition to the conductor. -/
theorem balance {j k n : ℝ} (hj : 0 ≤ j) (hn : n ≤ 2*(k+j)) :
    (3*n - (12*k/5)/2 ≤ 6*j + 24*k/5) ∧
    (2*n + (12*k/5)/3 ≤ 6*j + 24*k/5) ∧
    (12*n/5 ≤ 6*j + 24*k/5) := by
  constructor
  · linarith
  constructor <;> linarith

/-- The selected mass s and two decreasing distribution terms leave
the geometric means of their coefficients. -/
theorem levels {z b k j : ℝ} :
    min (1+z) (4*j + 4*k - z) ≤ 1/2+2*j+2*k ∧
    min (1+z) (b + 6*j + 24*k/5 - 3*z) ≤ 3/4+b/4+3*j/2+6*k/5 := by
  constructor
  · by_cases h : 1+z ≤ 1/2+2*j+2*k
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  · by_cases h : 1+z ≤ 3/4+b/4+3*j/2+6*k/5
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)

/-- After completion and the shell weights, both contributions decrease
with j and are strictly negative for a above 13/5. -/
theorem high_saving {a b j : ℝ} (ha : 13/5 < a) (hb : b ≤ a) (hj : 0 ≤ j) :
    (1/2 + 2*j + 2*(b-a+1) - b - 4*j ≤ 5/2 - a - 2*j) ∧
    (3/4 + b/4 + 3*j/2 + 6*(b-a+1)/5 - b - 4*j ≤ 39/20 - 3*a/4 - 2*j) ∧
    5/2 - a < 0 ∧ 39/20 - 3*a/4 < 0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The sixth moment handles every smaller conductor. -/
theorem low_saving {a b : ℝ} (ha : 13/5 < a) (hb : b ≤ 3*(a-1)/2) :
    (2 + b - 3*(a-1) ≤ 7/2 - 3*a/2) ∧
    (2 + 3*b - 6*(a-1) ≤ 7/2 - 3*a/2) ∧ 7/2 - 3*a/2 < 0 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Any strictly smaller positive exponent is available with a positive
amount of slack in the characteristic condition. -/
theorem choose_scale {β : ℝ} (h0 : 0 < β) (hb : β < 5/23) :
    ∃ a : ℝ, 13/5 < a ∧ (a+2)*β < 1 := by
  let e := 1 - (23/5)*β
  have he : 0 < e := by unfold e; linarith
  refine ⟨13/5 + e, by linarith, ?_⟩
  have h := mul_pos he (show 0 < 1-β by linarith)
  unfold e at *
  linarith

#print axioms large
#print axioms balance
#print axioms levels
#print axioms high_saving
#print axioms low_saving
#print axioms choose_scale

end ProximityGap.DyadicCharacterExponents
