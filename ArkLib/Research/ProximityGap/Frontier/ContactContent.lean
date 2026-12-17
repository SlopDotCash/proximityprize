/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card

/-! # Unit-content correction for the full-degree squarefree coefficient

The weight-twelve, degree-25 exceptional coefficient uses all the available
degree. Its content therefore costs at most the excess. This proves the two
grade-94 comparisons from their local inequalities and global budgets.
The independent cone and Newton counts remain computational inputs.
-/
set_option autoImplicit false

namespace ProximityGap.ContactContent
open Finset

/-- The last-variable degree of the primitive equation. -/
inductive Row | one | two

def Row.height : Row → ℕ
  | .one => 6843634284657587950274
  | .two => 6843622278176668599177

def Row.loss : Row → ℕ
  | .one => 4408268506334062033344
  | .two => 4408260446218968222455

def Row.source : Row → ℕ
  | .one => 88974911609428839907554953137031
  | .two => 88974573743243192130546503135339

def Row.ordinary : Row → ℕ
  | .one => 8243414934
  | .two => 8243413980

def Row.unit : Row → ℕ
  | .one => 7761894073
  | .two => 7761893310

def Row.reserve : Row → ℕ
  | .one => 89231595
  | .two => 89206024

/-- The two height cuts use the same marking. Large excess pays for
slope two, while the degree-27 cut uses slope ten over twenty-nine. -/
theorem slopes (e : ℕ) (h : 888334572 ≤ e) :
    2 * (2^29 - 1) ≤ 185407250 + e ∧ 10 * (2^29 - 1) ≤ 29 * 185407250 := by
  omega

/-- Both rows fail the price test without using the zero-order sites. -/
theorem uncorrected (r : Row) :
    10^9 * r.source < r.height * (240 * (2^29-1) * 32207204 +
      2^30 * r.ordinary) := by
  cases r <;> decide

/-- Sum the two local intercepts without enumerating the zero-order sites.
Each positive-content site costs at least one unit of the content budget.
The conclusion retains an explicit positive reserve in units of height. -/
theorem corrected {I : Type*} [Fintype I] (r : Row)
    (h g C : I → ℕ) (extra e : ℕ) (size : Fintype.card I = 2^30)
    (small : e ≤ 888334572)
    (content : (∑ i, h i) + extra ≤ e)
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

#print axioms slopes
#print axioms corrected
#print axioms uncorrected
end ProximityGap.ContactContent
