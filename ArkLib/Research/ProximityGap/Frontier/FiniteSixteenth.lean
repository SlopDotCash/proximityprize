/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# FiniteSixteenth

Standalone arithmetic and parameter-margin checks from `finite-sixteenth.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FiniteSixteenth

/-- Rate `1/16` parameters: `n = 2^30`, `k = 2^26`, `D = k - 1`, `A = 204,311,002`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 26
def D : ℕ := k - 1
def A : ℕ := 204311002
def gamma : ℕ := A - D + 4

/-- Safe error count and first failure lower bound: `n - A = 869,430,822`,
and first failure is at least `869,430,823`. -/
theorem safe_errors_and_first_failure :
    n - A = 869430822 ∧ n - A + 1 = 869430823 := by
  decide

/-- Primary margin check for `m = 1962`, cutoff `398861940503`, `l = 15`:
`m * A - 398861940503 - 14 * gamma = 75415419`. -/
theorem primary_margin_exact :
    1962 * A - 398861940503 - 14 * gamma = 75415419 := by
  decide

/-- Rate and starting-level inequalities: `6 * A >= n`, `8 * (A - k) >= n`,
`10 * (A - k) >= n`, and `730658 < k - 2600`. -/
theorem rate_and_level_checks :
    n ≤ 6 * A ∧ n ≤ 8 * (A - k) ∧ n ≤ 10 * (A - k) ∧ 730658 < k - 2600 := by
  decide

/-- Extra derivative order bound after the first cut:
`(8^3 - 1) + (8^2 - 1) + (8 - 1) = 581`, and `700 * 7 >= 4096 = 8^4`. -/
theorem taylor_offset_bounds :
    (8 ^ 3 - 1) + (8 ^ 2 - 1) + (8 - 1) = 581 ∧
    8 ^ 4 = 4096 ∧
    4096 ≤ 700 * 7 := by
  norm_num

/-- Characteristic headroom: `4096 * 10^44 < 2^250`. -/
theorem characteristic_headroom :
    4096 * 10 ^ 44 < 2 ^ 250 := by
  norm_num

/-- Rounded maximum charge at `(60, 27, 3)` plus exact slack equals the BLS scalar budget
`B = 154095187621958656428822154526901524485`. -/
theorem max_charge_and_slack :
    let B := 154095187621958656428822154526901524485
    let charge := 153783351953064403262407919138683672215
    let slack := 311835668894253166414235388217852270
    charge + slack = B ∧ charge < B := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.FiniteSixteenth
