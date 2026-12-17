/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Combinatorics.Enumerative.IncidenceProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exact integer budgets for third-order staircase charges

Combine the order-three and order-two incidence products before rounding.
This gives the least integer budget for a specified pair of stage sums;
rounding the two summands separately can lose a budget unit.
-/

set_option autoImplicit false

namespace ProximityGap.StaircaseChargeThreshold

/-- Numerator after using the common order-three denominator. -/
def numerator (n A k U V : ℕ) : ℕ :=
  (n-k+1) * (n-k+2) * ((n-k+3)*U + (A-k+3)*V)

/-- The denominator is positive even when natural subtraction truncates. -/
def denominator (A k : ℕ) : ℕ := (A-k+1) * (A-k+2) * (A-k+3)

theorem denominator_pos (A k : ℕ) : 0 < denominator A k := by
  unfold denominator
  positivity

theorem charge_eq (n A k U V : ℕ) :
    dimensionSensitiveIncidenceProduct n A k 1 3 * (U : ℚ) +
      dimensionSensitiveIncidenceProduct n A k 1 2 * (V : ℚ) =
        (numerator n A k U V : ℚ) / denominator A k := by
  simp only [dimensionSensitiveIncidenceProduct, numerator, denominator, Nat.mul_one,
    Nat.add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have h₁ : ((A-k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have h₂ : ((A-k : ℕ) : ℚ) + 2 ≠ 0 := by positivity
  have h₃ : ((A-k : ℕ) : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- A division-free test, with no restriction on the sizes of the parameters. -/
theorem charge_le_iff (n A k U V B : ℕ) :
    dimensionSensitiveIncidenceProduct n A k 1 3 * (U : ℚ) +
      dimensionSensitiveIncidenceProduct n A k 1 2 * (V : ℚ) ≤ B ↔
        numerator n A k U V ≤ B * denominator A k := by
  rw [charge_eq, div_le_iff₀ (by exact_mod_cast denominator_pos A k)]
  exact_mod_cast (Iff.rfl : numerator n A k U V ≤ B * denominator A k ↔
    numerator n A k U V ≤ B * denominator A k)

/-- The least integer budget for the combined charge. -/
def requiredBudget (n A k U V : ℕ) : ℕ :=
  (numerator n A k U V + denominator A k - 1) / denominator A k

theorem requiredBudget_le_iff (n A k U V B : ℕ) :
    requiredBudget n A k U V ≤ B ↔
      numerator n A k U V ≤ B * denominator A k := by
  have hd := denominator_pos A k
  unfold requiredBudget
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]
  rw [Nat.succ_mul]
  omega

/-- The exact field-size cutoff for tolerance `2⁻¹²⁸`, including floor rounding. -/
theorem charge_le_field_iff (n A k U V p : ℕ) :
    dimensionSensitiveIncidenceProduct n A k 1 3 * (U : ℚ) +
      dimensionSensitiveIncidenceProduct n A k 1 2 * (V : ℚ) ≤ (p / 2^128 : ℕ) ↔
        requiredBudget n A k U V * 2^128 ≤ p := by
  rw [charge_le_iff, ← requiredBudget_le_iff,
    Nat.le_div_iff_mul_le (by decide : 0 < 2^128)]

#print axioms charge_eq
#print axioms charge_le_iff
#print axioms requiredBudget_le_iff
#print axioms charge_le_field_iff

end ProximityGap.StaircaseChargeThreshold
