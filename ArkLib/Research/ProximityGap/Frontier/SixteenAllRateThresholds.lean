/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Exact Thresholds for Both Challenges on Sixteen Sites

Core counting inequalities and field-budget checks from
`sixteen-all-rate-thresholds.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.SixteenAllRateThresholds

/-- Four cubics on 16 sites can have at most `16 + 6 * 3 = 34` total
agreements with one center, ruling out four words with 9 agreements each. -/
theorem quarter_rate_four_cubic_bound {total : ℕ} (h : total ≤ 16 + 6 * 3) :
    ¬ (4 * 9 ≤ total) := by
  omega

/-- General padding rule on an injective grid of size `n` divisible by 4:
the pair bound `4 * t <= n + 18` gives `t <= n / 4 + 4`. -/
theorem padded_quarter_rate_floor {n t : ℕ} (hdiv : 4 ∣ n) (h : 4 * t ≤ n + 18) :
    t ≤ n / 4 + 4 := by
  omega

/-- Four lines on 16 sites can have at most `16 + 6 = 22` total agreements
with one center, ruling out four lines with 6 hits each. -/
theorem eighth_rate_four_line_bound {total : ℕ} (h : total ≤ 16 + 6) :
    ¬ (4 * 6 ≤ total) := by
  omega

/-- All-domain MCA criterion `k + 3 * (3 - 1) <= 16` and `k + 3 + 1 <= 16`
holds for all four message dimensions `k ∈ {8, 4, 2, 1}`. -/
theorem all_four_rates_mca_bounds :
    (8 + 6 ≤ 16 ∧ 8 + 4 ≤ 16) ∧
      (4 + 6 ≤ 16 ∧ 4 + 4 ≤ 16) ∧
      (2 + 6 ≤ 16 ∧ 2 + 4 ≤ 16) ∧
      (1 + 6 ≤ 16 ∧ 1 + 4 ≤ 16) := by
  norm_num

/-- Budget check for the explicit quartic field `F_{5700000067^4}`:
`5700000067 ≡ 3 (mod 16)` and `floor(5700000067^4 / 2^128) = 3`. -/
theorem explicit_quartic_field_budget :
    (5700000067 : ℕ) % 16 = 3 ∧
      (5700000067 : ℕ) ^ 4 / 2 ^ 128 = 3 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenAllRateThresholds
