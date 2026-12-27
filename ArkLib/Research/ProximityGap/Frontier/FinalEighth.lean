/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# FinalEighth

Standalone arithmetic and parameter-ceiling checks from `final-eighth.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FinalEighth

/-- Eighth-rate parameters: `n = 2^30`, `k = 2^27`, `D = k - 1`, `A = 310710570`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 27
def D : ℕ := k - 1
def A : ℕ := 310710570

/-- Safe error count and first failure lower bound: `n - A = 763,031,254`. -/
theorem safe_errors_and_first_failure :
    n - A = 763031254 ∧ n - A + 1 = 763031255 := by
  decide

/-- Basic rate and characteristic inequalities: `6 * A >= n`, `7 * (A - k) >= n`, and
`0 < A - D < n / 4`. -/
theorem rate_inequalities :
    n ≤ 6 * A ∧ n ≤ 7 * (A - k) ∧ 0 < A - D ∧ A - D < n / 4 := by
  decide

/-- Enlarged equation starting level check: `ceil(951200000 / 19) = 50063158 < k - 2600`. -/
theorem starting_level_below_cap :
    (951200000 + 18) / 19 = 50063158 ∧ 50063158 < k - 2600 := by
  decide

/-- Characteristic bound check: `7^4 * 10^44 < 2^250`. -/
theorem characteristic_headroom :
    7 ^ 4 * 10 ^ 44 < 2 ^ 250 := by
  norm_num

/-- All five table rounded ceilings are strictly below the BLS scalar budget
`B = 154095187621958656428822154526901524485`, and the max row `(23, 19, 3)` leaves the exact
spare `1608697998787772971961048003602479649`. -/
theorem all_ceilings_below_budget :
    let B := 154095187621958656428822154526901524485
    let m := 152486489623170883456861106523299044836
    150998967054193673664274981367870423701 < B ∧
    150830177944089649512013184274275493733 < B ∧
    152068056171006029568575581539122416769 < B ∧
    m < B ∧
    150957150945532860688214845365369325096 < B ∧
    B - m = 1608697998787772971961048003602479649 := by
  norm_num

/-- Reducible cubic split check: `b` in `[4, 10]` ensures `18 - b` in `[8, 14]`,
and `b + (18 - b) = 18`. -/
theorem reducible_split_balance (b : ℕ) (h1 : 4 ≤ b) (h2 : b ≤ 10) :
    8 ≤ 18 - b ∧ 18 - b ≤ 14 ∧ b + (18 - b) = 18 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.FinalEighth
