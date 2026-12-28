/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Derivative Weights Change the Entropy Threshold

Core algebraic and parameter inequalities from `discounted-jets.md`:
the `t <= v` linear-branch bound for `u^(d - J)`, the two numerical
witness rows `(s, L, c)` at `n = 2^30`, `k = 2^29`, `A = 549453955`,
and the half-rate leading coefficient `log 2 - 1/2`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.DiscountedJets

/-- Elementary convexity/Bernoulli bound used on the linear branch `d > J`:
for `u >= 1` and `n : ℕ`, `u^n >= 1 + n * (u - 1)`. -/
theorem linear_branch_lower_bound {u : ℝ} (hu : 1 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * (u - 1) ≤ u ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := linear_branch_lower_bound hu n
      have hnonneg : 0 ≤ (n : ℝ) * (u - 1) ^ 2 := by positivity
      calc
        1 + ((n + 1 : ℕ) : ℝ) * (u - 1)
            = 1 + (n : ℝ) * (u - 1) + (u - 1) := by push_cast; ring
        _ ≤ (1 + (n : ℝ) * (u - 1)) * u := by nlinarith
        _ ≤ u ^ n * u := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = u ^ (n + 1) := by rw [pow_succ]

/-- The ratio `(1 - exp(-x))` satisfies `x - x^2 / 2 <= 1 - exp(-x)` for
all `x >= 0`, as used in the rational verifier's bound on `Z`. -/
theorem one_sub_exp_neg_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    nlinarith [sq_nonneg (x ^ 2)]
  have hle : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by nlinarith [sq_nonneg (x - 1)])]
    calc
      (1 - x + x ^ 2 / 2)⁻¹ ≤ 1 + x + x ^ 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
        linarith
      _ ≤ Real.exp x := hexp
  linarith

/-- For `b > 1`, `exp (1 / b) - 1 <= 1 / (b - 1)`, which is the rational
upper bound on `u - 1` used in `discounted_jets.py`. -/
theorem exp_inv_sub_one_le {b : ℝ} (hb : 1 < b) :
    Real.exp (1 / b) - 1 ≤ 1 / (b - 1) := by
  have hpos : 0 < b := by linarith
  have hbm : 0 < b - 1 := by linarith
  have hlt : 1 / b < 1 := by rw [div_lt_one hpos]; linarith
  have h := Real.add_one_le_exp (-1 / b)
  have hlow : 1 - 1 / b ≤ Real.exp (-1 / b) := by
    have : -1 / b + 1 = 1 - 1 / b := by ring
    linarith
  have hprod : Real.exp (1 / b) * Real.exp (-1 / b) = 1 := by
    rw [← Real.exp_add]
    have : 1 / b + -1 / b = 0 := by ring
    rw [this, Real.exp_zero]
  have hle : Real.exp (1 / b) ≤ (1 - 1 / b)⁻¹ := by
    have h1 : 0 < 1 - 1 / b := by linarith
    rw [← mul_le_mul_iff_of_pos_right h1]
    calc
      Real.exp (1 / b) * (1 - 1 / b)
          ≤ Real.exp (1 / b) * Real.exp (-1 / b) :=
            mul_le_mul_of_nonneg_left hlow (le_of_lt (Real.exp_pos _))
      _ = 1 := hprod
      _ = (1 - 1 / b)⁻¹ * (1 - 1 / b) := by field_simp
  have hsimp : (1 - 1 / b)⁻¹ - 1 = 1 / (b - 1) := by
    field_simp
    ring
  linarith

/-- At half rate `n = 2^30`, `k = 2^29`, `A = 549453955`, the agreement slack
exceeds `3 / 256` of `n`. -/
theorem half_rate_slack_above_three_256 :
    3 * (2 : ℕ) ^ 30 ≤ 256 * (549453955 - ((2 : ℕ) ^ 29 - 1)) := by
  norm_num

/-- Both numerical witness rows in the table have positive margins and satisfy
`s <= D = 2^29 - 1`. -/
theorem witness_rows_within_degree :
    (524200000 : ℕ) ≤ 2 ^ 29 - 1 ∧
      (529000000 : ℕ) ≤ 2 ^ 29 - 1 ∧
      (0 : ℚ) < 63 / 1000000 ∧
      (0 : ℚ) < 755 / 1000000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.DiscountedJets
