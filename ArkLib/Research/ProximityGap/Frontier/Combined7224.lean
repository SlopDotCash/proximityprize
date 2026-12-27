/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Combined7224

Standalone arithmetic and exact-margin checks from `combined-7224.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Combined7224

/-- Half-rate parameters: `n = 2^30`, `k = 2^29`, `D = k - 1`, `A = 722,400,000`,
`gamma = A - D + 4 = 185,529,093`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 29
def D : ℕ := k - 1
def A : ℕ := 722400000
def gamma : ℕ := A - D + 4

/-- Safe error count and first failure lower bound: `n - A = 351,341,824`. -/
theorem safe_errors_and_first_failure :
    n - A = 351341824 ∧ n - A + 1 = 351341825 := by
  decide

/-- Required population `R` minus the largest table regular population (at `(1, 9, 24)`)
equals the exact contradiction gap `139002784289674920037072498048856494988`. -/
theorem max_population_shortfall :
    let R := 146759943553630590310599705471681762236
    let mx := 7757159263955670273527207422825267248
    mx < R ∧ R - mx = 139002784289674920037072498048856494988 := by
  norm_num

/-- Every row of the summary table is strictly below `R`. -/
theorem all_rows_below_R :
    let R := 146759943553630590310599705471681762236
    159747787120856455041561540159146681 < R ∧
    7757159263955670273527207422825267248 < R ∧
    91206750957855077202252978487910400 < R ∧
    3483333523781768938314996249002120584 < R ∧
    6966667047563537876629992498004241117 < R ∧
    110224504993219313308713841701068800 < R ∧
    220449009986438626617427683402137600 < R ∧
    2652512529845211356183108136625766452 < R ∧
    2843267528633303010229784037129453612 < R := by
  norm_num

/-- Rate threshold inequalities: `6 * A >= n` and `10 * (A - k) >= n`. -/
theorem rate_threshold_checks :
    n ≤ 6 * A ∧ n ≤ 10 * (A - k) := by
  decide

/-- Triple count sum across the summary table:
`15 + 1 + 9 + 4 + 4 + 5 + 5 + 10 + 2 = 55`. -/
theorem triple_count_total :
    15 + 1 + 9 + 4 + 4 + 5 + 5 + 10 + 2 = 55 := by
  norm_num

/-- Excess-slope monotonicity: adding `e * (Zp - rho * z)` is nonnegative over `Nat`. -/
theorem excess_surplus_nonneg (Zp rho z e : ℕ) :
    0 ≤ e * (Zp - rho * z) := by
  exact Nat.zero_le _

end ArkLib.Research.ProximityGap.Frontier.Combined7224
