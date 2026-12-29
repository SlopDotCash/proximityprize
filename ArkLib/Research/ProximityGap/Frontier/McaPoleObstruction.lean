/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Arithmetic Bounds for the MCA Pole Obstruction

Formalizes the inclusion-exclusion inequality, saving fraction, error-unit
count, greedy pair pigeonhole bound, and final label-budget comparison from the
sponsor-prime 131-root external-evaluation pole obstruction note.

Main results:
- `mca_pole_inclusion_exclusion`: for all `h : ℕ`,
  `(if 2 ≤ h then (1 : ℤ) else 0) ≥ h.choose 2 - 2 * h.choose 3`.
- `mca_pole_saving_fraction`:
  `(1 / 4) * (choose 6 2 / 64 - 2 * choose 6 3 / 512) = 5 / 128` and
  `1 - 5 / 128 = 123 / 128`.
- `mca_pole_error_units`: `1 + choose 6 2 + 4 * choose 6 3 = 96`.
- `mca_pole_greedy_pigeonhole`: `choose 56 2 > 6 * 251`, and the 31-coordinate
  maximum squared norm `31 * 16 = 496` is strictly below `25611`.
- `mca_pole_label_budget_check`: exact comparison of the upper bound
  `335076784586555631187387318235020847719` against the budget
  `340079867343455605185861918074928627712`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Inclusion-exclusion lower bound for at least two active blocks:
`1_{h ≥ 2} ≥ C(h, 2) - 2 * C(h, 3)` for every natural number `h`. -/
theorem mca_pole_inclusion_exclusion (h : ℕ) :
    (h.choose 2 : ℤ) - 2 * (h.choose 3 : ℤ) ≤ if 2 ≤ h then 1 else 0 := by
  by_cases h0 : h = 0
  · subst h0; norm_num
  by_cases h1 : h = 1
  · subst h1; norm_num
  by_cases h2 : h = 2
  · subst h2; norm_num
  by_cases h3 : h = 3
  · subst h3; norm_num
  have hge4 : 4 ≤ h := by omega
  have hif : (if 2 ≤ h then (1 : ℤ) else 0) = 1 := if_pos (by omega)
  rw [hif]
  have hc2 : (2 : ℤ) * (h.choose 2 : ℤ) = (h : ℤ) * ((h : ℤ) - 1) := by
    have := Nat.choose_two_right h
    have hmul : 2 * h.choose 2 = h * (h - 1) := by
      rw [this]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
    zify [show 1 ≤ h by omega] at hmul
    linarith
  have hc3 : (6 : ℤ) * (h.choose 3 : ℤ) = (h : ℤ) * ((h : ℤ) - 1) * ((h : ℤ) - 2) := by
    have hdesc : h.descFactorial 3 = h * (h - 1) * (h - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_zero, Nat.sub_zero]
      ring
    have hmul : 6 * h.choose 3 = h * (h - 1) * (h - 2) := by
      have hfac := Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial h 3)
      rw [← Nat.choose_eq_descFactorial_div_factorial, hdesc] at hfac
      simpa [Nat.factorial] using hfac
    zify [show 1 ≤ h by omega, show 2 ≤ h by omega] at hmul
    linarith
  have hz : (4 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hge4
  have h6 : 6 * ((h.choose 2 : ℤ) - 2 * (h.choose 3 : ℤ)) =
      (h : ℤ) * ((h : ℤ) - 1) * (7 - 2 * (h : ℤ)) := by
    nlinarith
  nlinarith

/-- One quarter of the inclusion-exclusion saving across six blocks equals
`5 / 128`, leaving the factor `123 / 128`. -/
theorem mca_pole_saving_fraction :
    (1 : ℚ) / 4 * ((Nat.choose 6 2 : ℚ) / 64 - 2 * (Nat.choose 6 3 : ℚ) / 512) = 5 / 128 ∧
    (1 : ℚ) - 5 / 128 = 123 / 128 := by
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  rw [hc2, hc3]
  norm_num

/-- Total Fourier error units after including the initial term, `C(6, 2)`
pairs, and `2 * 2 * C(6, 3)` triples. -/
theorem mca_pole_error_units :
    1 + Nat.choose 6 2 + 4 * Nat.choose 6 3 = 96 := by
  decide

/-- Greedy selection pigeonhole bound (`C(56, 2) > 6 * 251`) and the
31-coordinate squared-length comparison (`31 * 16 = 496 < 25611`). -/
theorem mca_pole_greedy_pigeonhole :
    6 * 251 < Nat.choose 56 2 ∧ 31 * 16 = 496 ∧ 496 < 25611 := by
  have hc : Nat.choose 56 2 = 1540 := by decide
  rw [hc]
  norm_num

/-- Exact comparison between the computed upper bound on external-evaluation
labels and the budget `floor(p / 2^128)` at `p = 65497 * 2^240 + 1`. -/
theorem mca_pole_label_budget_check :
    335076784586555631187387318235020847719 <
      340079867343455605185861918074928627712 ∧
    (65497 * 2 ^ 240 + 1) / 2 ^ 128 =
      340079867343455605185861918074928627712 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
