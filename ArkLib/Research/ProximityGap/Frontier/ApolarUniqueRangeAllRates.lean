/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Uniform MCA Bound Through Unique Decoding

Core parameter, slack, monotonicity, and budget-interval inequalities from
`apolar-unique-range-all-rates.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.ApolarUniqueRangeAllRates

/-- For `n - k = 2 * a`, `k >= 2`, and `3 * k <= n + 2`, we have `n <= 3 * a + 1`. -/
theorem endpoint_n_le_three_a_add_one {n k a : ℕ}
    (hdiff : n - k = 2 * a) (hkn : k ≤ n) (h3k : 3 * k ≤ n + 2) :
    n ≤ 3 * a + 1 := by
  omega

/-- Slack inequality below the endpoint: for `1 <= e < a` with `n - k = 2 * a`,
the slack `S_e = n - k + 1 - 2 * e` is at least `3`, and
`2 * (1 + e / 3) <= e + 1`. -/
theorem below_endpoint_slack_and_bound {e a : ℕ} (he1 : 1 ≤ e) (hea : e < a) :
    3 ≤ 2 * a + 1 - 2 * e ∧ 2 * (1 + e / 3) ≤ e + 1 := by
  omega

/-- Key inequality for the moving-pencil budget interval: for `k + 2 * a = n`,
`n < 3 * a`, and `2 <= j <= a`, we have `n < j * (2 * a + 3 - 2 * j)`. -/
theorem moving_pencil_key_inequality {n k a j : ℕ}
    (hsum : k + 2 * a = n) (hna : n < 3 * a)
    (hj2 : 2 ≤ j) (hja : j ≤ a) :
    n < j * (2 * a + 3 - 2 * j) := by
  have h1 : j * (2 * a + 3 - 2 * j) = 2 * (j - 2) * (a - j) + 4 * a - j := by
    have hsub1 : 2 * j ≤ 2 * a + 3 := by omega
    have hsub2 : j ≤ 4 * a := by omega
    have hsub3 : j ≤ 2 * (j - 2) * (a - j) + 4 * a := by omega
    zify [hj2, hja, hsub1, hsub2, hsub3]
    ring
  rw [h1]
  omega

/-- Production quarter-rate endpoint counts at `n = 2^30`:
`e = 3 * n / 8 - 1` gives `402653184`, and `e = 3 * n / 8` gives
`2 * e + 2 = 805306370`. -/
theorem quarter_rate_endpoint_counts :
    let n := (2 : ℕ) ^ 30
    let e := 3 * n / 8
    e = 402653184 ∧ 2 * e + 2 = 805306370 := by
  norm_num

/-- Budget checks for the two explicit prime fields in the table:
`floor(p1 / 2^128) = 268435458` and `floor(p2 / 2^128) = 402653184`. -/
theorem table_prime_budgets :
    (91343853062927602073649116268957764822404956161 : ℕ) / 2 ^ 128 = 268435458 ∧
      (137015778580855056324475321314283763769844695041 : ℕ) / 2 ^ 128 = 402653184 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ApolarUniqueRangeAllRates
