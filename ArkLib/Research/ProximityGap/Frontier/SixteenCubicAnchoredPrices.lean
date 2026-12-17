/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Anchored cubic invoices

Kernel-checked weighted double counting, the complete one-core integer stencil,
and the constant-direction numerical assembly. The eighteen-stencil replay and
geometric assembly into the unconditional M8 bound are written in
`sixteen-cubic-anchored-prices.md`, not asserted by this module.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicAnchoredPrices
open Finset

/-- An invoice with nonnegative anchor prices is paid by column capacities. -/
theorem invoice_budget {I J : Type*} [Fintype I] [Fintype J]
    (charge : I → J → ℚ) (weight : J → ℚ) (unit : ℚ)
    (row : ∀ i, unit ≤ ∑ j, charge i j)
    (column : ∀ j, ∑ i, charge i j ≤ weight j) :
    (Fintype.card I : ℚ) * unit ≤ ∑ j, weight j := by
  calc
    (Fintype.card I : ℚ) * unit = ∑ _i : I, unit := by simp
    _ ≤ ∑ i, ∑ j, charge i j := sum_le_sum fun i _ => row i
    _ = ∑ j, ∑ i, charge i j := sum_comm
    _ ≤ ∑ j, weight j := sum_le_sum fun j _ => column j

/-- A unique six-core is the only discount from capacity three on eight hits. -/
theorem short_invoice {total core unit : ℚ}
    (h : 15 * unit + 2 * core ≤ 5 * total) :
    unit ≤ total / 3 - 2 * core / 15 := by linarith

/-- Every longer outsider has capacity at most five on each of its anchors. -/
theorem long_invoice {total unit : ℚ} (h : 5 * unit ≤ total) :
    unit ≤ total / 5 := by linarith

/-- Integral price of all four-anchors on `a` exterior and `b` core sites. -/
def oneWeight (a b : ℕ) : ℕ := 1100 * a.choose 3 * b + 469 * a.choose 4

theorem one_short (b : ℕ) (hb : b ≤ 3) :
    30000 ≤ oneWeight (8 - b) b := by
  interval_cases b <;> norm_num [oneWeight, Nat.choose]

theorem one_discount (b c : ℕ) (hb : b ≤ 3) (hc : c ≤ b)
    (hout : 6 - c ≤ 8 - b) :
    150000 + 2 * oneWeight (6 - c) c ≤ 5 * oneWeight (8 - b) b := by
  have hc3 : c ≤ 3 := by omega
  interval_cases b <;> interval_cases c <;> norm_num [oneWeight, Nat.choose] at *

theorem one_long (a b : ℕ) (ha : a ≤ 9) (hb : b ≤ 3) (hs : 9 ≤ a + b) :
    50000 ≤ oneWeight a b := by
  interval_cases a <;> interval_cases b <;> norm_num [oneWeight, Nat.choose] at *

theorem one_total : oneWeight 9 7 = 705894 := by norm_num [oneWeight, Nat.choose]

theorem outsider_bounds (a b c : ℕ)
    (ha : 10000 * a ≤ 705894) (hb : 10000 * b ≤ 591992)
    (hc : 10000 * c ≤ 440356) : a ≤ 70 ∧ b ≤ 59 ∧ c ≤ 44 := by omega

/-- Counts for three or more constant-direction rich heads on thirteen zero sites. -/
theorem thirteen_zero (heads others five : ℕ) (hh : heads ≤ 5)
    (ho : 15 * others + 35 * heads ≤ 715) (hf : five ≤ 13) :
    others + 3 * heads + five + 1 ≤ 65 := by omega

/-- Fourteen zero sites require every new cubic to use both exterior sites. -/
theorem fourteen_zero (heads others : ℕ) (hh : 3 ≤ heads)
    (ho : 15 * others + 35 * heads ≤ 1001) : others + 2 * heads + 1 ≤ 66 := by omega

/-- The finite case assembly, separate from its written geometric hypotheses. -/
theorem sector_maximum (n : ℕ)
    (h : n ≤ 84 ∨ n ≤ 79 ∨ n ≤ 77 ∨ n ≤ 71 ∨ n ≤ 72 ∨ n ≤ 66) :
    n ≤ 84 := by omega

#print axioms invoice_budget
#print axioms short_invoice
#print axioms long_invoice
#print axioms one_short
#print axioms one_discount
#print axioms one_long
#print axioms one_total
#print axioms outsider_bounds
#print axioms thirteen_zero
#print axioms fourteen_zero
#print axioms sector_maximum
end ProximityGap.SixteenCubicAnchoredPrices
