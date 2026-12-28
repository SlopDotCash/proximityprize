/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# High Contact and Long Monomials at Quarter Rate

Core arithmetic identities and inequalities from `long-quarter.md`.
Covers the agreement/error split at `n = 2^30`, `k = 2^28`, the weight-eleven
slack parameter, the ordinate-degree cap on positive-slot monomials of length
`3 <= r <= 9`, the proper auxiliary cap fit, and the terminal ceiling margin.
-/

namespace ArkLib.Research.ProximityGap.Frontier.LongQuarter

/-- At `n = 2^30`, agreement count `A = 474343371` and safe error count
`599398453` sum to `n`. -/
theorem quarter_agreement_error_partition :
    474343371 + 599398453 = (2 : ℕ) ^ 30 := by
  norm_num

/-- For `D = 2^28 - 1` and `A = 474343371`, `gamma = A - D + 4 = 205907920`. -/
theorem quarter_gamma_value :
    474343371 - ((2 : ℕ) ^ 28 - 1) + 4 = 205907920 := by
  norm_num

/-- For `e >= 33000000`, `gamma = 205907920`, and `D = 2^28 - 1`, the slope
inequality `8 * D <= 9 * (gamma + e)` holds. -/
theorem slope_eight_ninths_bound {e : ℕ} (he : 33000000 ≤ e) :
    8 * ((2 : ℕ) ^ 28 - 1) ≤ 9 * (205907920 + e) := by
  omega

/-- For length `r` with `3 <= r <= 9`, the ordinate-degree cap
`min (23 - r) (49 - 5 * r)` equals `23 - r` for `r <= 6` and `49 - 5 * r`
for `r >= 7`. -/
theorem ordinate_degree_cap_switch {r : ℕ} (h3 : 3 ≤ r) (h9 : r ≤ 9) :
    min (23 - r) (49 - 5 * r) = if r ≤ 6 then 23 - r else 49 - 5 * r := by
  split_ifs <;> omega

/-- The two proper auxiliary caps `(1784367, 987073)` fit within the Late caps
`(42410400, 23457299)`. -/
theorem auxiliary_caps_fit_late :
    (1784367 : ℕ) ≤ 42410400 ∧ (987073 : ℕ) ≤ 23457299 := by
  norm_num

/-- The ordinary terminal ceiling at `(16, 12, 2)` is strictly below the
minimum budget by `1134699772891460151236794899537031202`. -/
theorem terminal_ceiling_margin :
    (152960487849067196277585359627364493283 : ℕ) +
      1134699772891460151236794899537031202 =
      154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.LongQuarter
