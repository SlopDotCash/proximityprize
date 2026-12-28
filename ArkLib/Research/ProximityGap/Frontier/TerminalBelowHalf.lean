/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# TerminalBelowHalf

Standalone arithmetic and exact-margin checks from `terminal-below-half.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.TerminalBelowHalf

/-- Half-rate parameters: `n = 2^30`, `D = 2^29 - 1`, `A = 723,000,000`, `A' = 722,000,000`,
`gamma = A - D + 4 = 186,129,093`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 723000000
def Ap : ℕ := 722000000
def gamma : ℕ := A - D + 4

theorem parameter_identities :
    gamma = 186129093 ∧ Ap - D + 4 = 185129093 := by
  decide

/-- Aggregate section caps check: `(4 * 26896, 4 * 14624) = (107584, 58496)`. -/
theorem first_row_aggregate_caps :
    4 * 26896 = 107584 ∧ 4 * 14624 = 58496 := by
  norm_num

/-- Variance bound check for both `Q = 0.45550` and `Q = 0.45400`:
`0 < Q - (A / n)^2 < 1 / 400`. -/
theorem variance_bound_in_interval :
    let s := (A : ℚ) / (n : ℚ)
    0 < (45550 : ℚ) / 100000 - s ^ 2 ∧
    (45550 : ℚ) / 100000 - s ^ 2 < 1 / 400 ∧
    0 < (45400 : ℚ) / 100000 - s ^ 2 ∧
    (45400 : ℚ) / 100000 - s ^ 2 < 1 / 400 := by
  dsimp only
  norm_num [A, n]

/-- Length-10 band entry count check: `L_10` has length `10`. -/
def L10 : List ℕ := [10, 5, 3, 2, 2, 1, 1, 1, 1, 1]

theorem L10_length_exact : L10.length = 10 := by
  decide

/-- Moment row counts sum: `106 + 321 + 57 = 484`. -/
theorem moment_row_total : 106 + 321 + 57 = 484 := by
  norm_num

/-- All five table rows have strictly positive floors in non-tight, tight, and high-`e` columns. -/
theorem section_floors_positive :
    0 < 396441 ∧ 0 < 26022 ∧ 0 < 417955 ∧ 0 < 59755 ∧ 0 < 501096 ∧
    0 < 3871 ∧ 0 < 6906 ∧ 0 < 21332 ∧ 0 < 24045 ∧ 0 < 184886 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.TerminalBelowHalf
