/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# LeadingCubicHit

Standalone algebraic and parameter checks from `leading-cubic-hit.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LeadingCubicHit

/-- Quarter-rate parameters: `n = 2^30`, `k = 2^28`, `D = k - 1`, `A = 474,000,000`,
`gamma = A - D + 4`, `U = 42,000,000`. -/
def n : ℕ := 2 ^ 30
def k : ℕ := 2 ^ 28
def D : ℕ := k - 1
def A : ℕ := 474000000
def gamma : ℕ := A - D + 4
def U : ℕ := 42000000

/-- Completing-the-square identity for the high-contact averaging bound:
`10 * (x - s)^2 - 2 * x + 1 = 10 * (x - s - 1 / 10)^2 + 9 / 10 - 2 * s`. -/
theorem high_contact_square_identity (x s : ℚ) :
    10 * (x - s) ^ 2 - 2 * x + 1 = 10 * (x - s - 1 / 10) ^ 2 + 9 / 10 - 2 * s := by
  ring

/-- Nonnegativity of `10 * (x - s)^2 - (2 * x - 1)` whenever `s <= 9 / 20`. -/
theorem high_contact_pointwise_bound (x s : ℚ) (hs : s ≤ 9 / 20) :
    2 * x - 1 ≤ 10 * (x - s) ^ 2 := by
  have hsq : 0 ≤ (x - s - 1 / 10) ^ 2 := sq_nonneg _
  have hid := high_contact_square_identity x s
  linarith

/-- Rate and slope-ratio checks: `n < 6 * A`, `n < 10 * (A - k)`, `3/4 <= gamma/D`,
and `3/5 <= (gamma - U)/D`. -/
theorem rate_and_slope_checks :
    n < 6 * A ∧ n < 10 * (A - k) ∧
    3 * D ≤ 4 * gamma ∧ 3 * D ≤ 5 * (gamma - U) := by
  decide

/-- Uniform order sum `m * A = 2000 * 474,000,000 = 948,000,000,000`, strictly below
the high-contact order sum `950,768,316,669`. -/
theorem order_sum_comparison :
    2000 * A = 948000000000 ∧ 948000000000 < 950768316669 := by
  decide

/-- All four regular population bounds are strictly below `2^254` (and hence below `p`). -/
theorem population_bounds_below_2_254 :
    1362105585635154826946773205532683 < 2 ^ 254 ∧
    1465473774495461606150928173973516 < 2 ^ 254 ∧
    1568841963355768385355083142414349 < 2 ^ 254 ∧
    1672210152216075164559238110855182 < 2 ^ 254 := by
  norm_num

/-- Nonnegativity check for the uniform multiplicity: `2685 * A < 2000 * n`. -/
theorem uniform_orders_nonneg :
    2685 * A < 2000 * n := by
  decide

end ArkLib.Research.ProximityGap.Frontier.LeadingCubicHit
