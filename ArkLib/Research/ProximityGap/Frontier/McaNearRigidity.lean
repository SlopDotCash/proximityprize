/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaNearRigidity

Standalone table and quantitative-bound checks from `mca-near-rigidity.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaNearRigidity

/-- Exact `h = t0 - (k - 1)` values for the four rates at `n = 2^30`. -/
theorem table_h_values :
    553648132 - (2 ^ 29 - 1) = 16777221 ∧
    281018368 - (2 ^ 28 - 1) = 12582913 ∧
    146800640 - (2 ^ 27 - 1) = 12582913 ∧
    73400320 - (2 ^ 26 - 1) = 6291457 := by
  decide

/-- Exact `L = floor(h * t0 / (10 * n))` values for the four rates at `n = 2^30`. -/
theorem table_L_values :
    16777221 * 553648132 / (10 * 2 ^ 30) = 865075 ∧
    12582913 * 281018368 / (10 * 2 ^ 30) = 329318 ∧
    12582913 * 146800640 / (10 * 2 ^ 30) = 172032 ∧
    6291457 * 73400320 / (10 * 2 ^ 30) = 43008 := by
  decide

/-- Exact `floor(lambda / 4)` where `lambda = L * (t0 / n)^2 / 20` for the four rates. -/
theorem table_lambda_quarter_floors :
    865075 * 553648132 ^ 2 / (80 * (2 ^ 30) ^ 2) = 2874 ∧
    329318 * 281018368 ^ 2 / (80 * (2 ^ 30) ^ 2) = 281 ∧
    172032 * 146800640 ^ 2 / (80 * (2 ^ 30) ^ 2) = 40 ∧
    43008 * 73400320 ^ 2 / (80 * (2 ^ 30) ^ 2) = 2 := by
  norm_num

/-- BLS noncollinearity gain differences from the quantitative table. -/
theorem bls_noncollinearity_gains :
    56921738 - 56916530 = 5208 ∧
    44126960 - 44126450 = 510 ∧
    25845526 - 25845453 = 73 ∧
    14058860 - 14058856 = 4 := by
  norm_num

/-- Slope-degree bound `w <= 7`: if `w * C(R, 2) < q` and `q < 4 * R * (R - 1)` with `R >= 2`,
then `w <= 7`. -/
theorem degree_seven_direction_cap (w R q : ℕ) (hR : 2 ≤ R)
    (h1 : w * (R * (R - 1) / 2) < q) (h2 : q < 4 * R * (R - 1)) : w ≤ 7 := by
  have hd : 2 ∣ R * (R - 1) := Nat.even_mul_pred_self R |>.two_dvd
  have hmul : 2 * (R * (R - 1) / 2) = R * (R - 1) := Nat.mul_div_cancel' hd
  have hpos : 0 < R * (R - 1) := Nat.mul_pos (by omega) (by omega)
  have hlt : w * (R * (R - 1)) < 8 * (R * (R - 1)) := by nlinarith
  have hw8 : w < 8 := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- Slack inequality step: `m * (q - n) <= lambda * (B + a)^2` follows from
`m <= lambda / 4` and `q <= 4 * (B + 1)^2` whenever `1 <= a`. -/
theorem slack_lambda_bound (m q n B a lam : ℚ)
    (hm0 : 0 ≤ m) (hlam : 0 ≤ lam) (hn : 0 ≤ n) (hB : 0 ≤ B) (ha : 1 ≤ a)
    (hm : m ≤ lam / 4) (hq : q ≤ 4 * (B + 1) ^ 2) :
    m * (q - n) ≤ lam * (B + a) ^ 2 := by
  have h1 : q - n ≤ 4 * (B + a) ^ 2 := by nlinarith
  have h2 : m * (q - n) ≤ (lam / 4) * (4 * (B + a) ^ 2) := by
    by_cases hqn : 0 ≤ q - n
    · exact mul_le_mul hm h1 hqn (by linarith)
    · have : m * (q - n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 (le_of_not_ge hqn)
      nlinarith
  linarith

end ArkLib.Research.ProximityGap.Frontier.McaNearRigidity
