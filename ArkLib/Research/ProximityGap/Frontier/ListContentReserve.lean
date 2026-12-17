/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card

/-! # The exceptional grade-93 signed comparison

For the two last-variable degrees, the smaller intercept on sites
with zero content order pays for the missing degree. The local
Newton inequality, height budget and discriminant estimate are
explicit hypotheses. This step does not construct the interpolant.
-/
set_option autoImplicit false

namespace ProximityGap.ListContentReserve
open Finset

/-- The last-variable degree of the primitive equation. -/
inductive Row | one | two

def Row.height : Row → ℕ
  | .one => 6844187247427456981374
  | .two => 6844175694036515160561

def Row.loss : Row → ℕ
  | .one => 4408670719325060006718
  | .two => 4408662961930557863379

def Row.source : Row → ℕ
  | .one => 92594486500733129549363515415626
  | .two => 92594028017502744877279075622367

def Row.ordinary : Row → ℕ
  | .one => 8243553527
  | .two => 8243552559

def Row.unit : Row → ℕ
  | .one => 7762001672
  | .two => 7762000935

def Row.reserve : Row → ℕ
  | .one => 76914940
  | .two => 76871787

/-- Both rows fail the price test without using the zero-order sites. -/
theorem uncorrected (r : Row) :
    10^9 * r.source < r.height * (240 * (2^29-1) * 32207204 +
      10^9 * (2^29-1) + 2^30 * r.ordinary) := by
  cases r <;> decide

/-- Sum the two local intercepts without enumerating the zero-order sites.
Each positive-content site costs at least one unit of the content budget.
The conclusion retains an explicit positive reserve in units of height. -/
theorem corrected {I : Type*} [Fintype I] (r : Row)
    (h g C : I → ℕ) (extra e : ℕ) (size : Fintype.card I = 2^30)
    (small : e ≤ 2 * (2^29-1) / 3)
    (content : (∑ i, h i) + extra ≤ (2^29-1) + e)
    (disc : ∑ i, C i ≤ 240 * (2^29-1) + 30*extra)
    (site : ∀ i, 10^9 * r.loss * g i ≤ r.height *
      (10^9 * h i + 32207204 * C i + if h i = 0 then r.unit else r.ordinary)) :
    r.loss * (∑ i, g i) + r.reserve * r.height ≤ r.source + r.height * e := by
  have localBound (i : I) (_ : i ∈ (univ : Finset I)) :
      10^9 * r.loss * g i ≤ r.height * (10^9 * h i + 32207204 * C i +
        r.unit + (r.ordinary - r.unit) * h i) := by
    refine (site i).trans (Nat.mul_le_mul_left _ ?_)
    by_cases zero : h i = 0
    · simp [zero]
    · rw [ite_eq_right zero]
      have pay := Nat.mul_le_mul_left (r.ordinary - r.unit)
        (show 1 ≤ h i by omega)
      rw [mul_one] at pay
      omega
  have total := sum_le_sum localBound
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    size] at total
  cases r <;>
    simp only [Row.unit, Row.ordinary, Row.loss, Row.height, Row.source, Row.reserve] at total ⊢ <;>
    omega

#print axioms corrected
#print axioms uncorrected
end ProximityGap.ListContentReserve
