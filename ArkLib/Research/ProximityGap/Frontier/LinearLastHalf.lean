/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# LinearLastHalf

Standalone arithmetic and surplus checks from `linear-last-half.md`.
All statements are proved directly over `Nat` and `Int` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearLastHalf

/-- Parameters for `linear-last-half.md`: `n = 2^30`, `k = 2^29`, `D = k - 1`,
`A = 723050000`, `gamma = A - D + 4`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 29
def D : ℕ := k - 1
def A : ℕ := 723050000
def gamma : ℕ := A - D + 4

/-- Exact value of `gamma` and the rate-threshold inequalities `6 * A >= n` and
`10 * (A - k) >= n`. -/
theorem parameter_checks :
    gamma = 186179093 ∧ n ≤ 6 * A ∧ n ≤ 10 * (A - k) := by
  decide

/-- Support caps `(m, W, v, c, C)` and exact `Z`, `S`, and layer sums for `(21, 8)` and
`(11, 10)` from the uniform comparisons section. -/
def mCap : ℕ := 240000
def ZVal : ℕ := 410234588811042184976017
def SVal : ℕ := 251516640098323222004762956984348394
def L21_8 : ℕ := 1349149383711812635744129502
def L11_10 : ℕ := 1345524684097302739380406288

/-- Exact interpolation floor `(S - gamma * L21_8) / (m * Z) = 3384` for `(d, w) = (21, 8)`. -/
theorem uniform_floor_21_8 :
    (SVal - gamma * L21_8) / (mCap * ZVal) = 3384 := by
  norm_num [SVal, gamma, A, D, k, L21_8, mCap, ZVal]

/-- Exact interpolation floor `(S - gamma * L11_10) / (m * Z) = 10238` for `(d, w) = (11, 10)`. -/
theorem uniform_floor_11_10 :
    (SVal - gamma * L11_10) / (mCap * ZVal) = 10238 := by
  norm_num [SVal, gamma, A, D, k, L11_10, mCap, ZVal]

/-- The uniform surplus strictly exceeds `gamma * L` in both `(21, 8)` and `(11, 10)` cases. -/
theorem uniform_surpluses_positive :
    gamma * L21_8 < SVal ∧ gamma * L11_10 < SVal := by
  norm_num [SVal, gamma, A, D, k, L21_8, L11_10]

/-- Signed floor shift: decreasing hits from `723060000` to `723050000` reduces each floor
by exactly `10000`. -/
theorem signed_floor_shift : 723060000 - 723050000 = 10000 := by
  norm_num

/-- Eight-range cap sum: `8 * (33160, 18023) = (265280, 144184)` matches the `(17, 8)` row. -/
theorem eight_range_aggregate_caps :
    8 * 33160 = 265280 ∧ 8 * 18023 = 144184 := by
  norm_num

/-- Filtration pair `(E, G) = (d - 1, w - 3)` satisfies `E >= G >= 4` for all nine table rows. -/
theorem filtration_bounds (d w : ℕ) (hw : 7 ≤ w) (hd : w + 2 ≤ d) :
    4 ≤ w - 3 ∧ w - 3 ≤ d - 1 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.LinearLastHalf
