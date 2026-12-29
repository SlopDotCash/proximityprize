/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Half-Rate List Threshold at Length 32 and Budget Three

Exact norm-table, pair-bound, and construction arithmetic checks from
`mu32-list-threshold-large-characteristic.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.Mu32ListThresholdLargeCharacteristic

/-- All degree-7 and degree-8 odd-norm log2 ceilings (times 1024) are
strictly below `128 * 1024 = 131072`, and all degree-9 entries are strictly
below `133 * 1024 = 136192`. -/
theorem odd_norm_ceilings_within_threshold :
    (120222 : ℕ) < 128 * 1024 ∧ 116890 < 128 * 1024 ∧
      117580 < 128 * 1024 ∧ 110488 < 128 * 1024 ∧
      130246 < 128 * 1024 ∧ 125958 < 128 * 1024 ∧
      121680 < 128 * 1024 ∧ 117656 < 128 * 1024 ∧
      135522 < 133 * 1024 ∧ 134504 < 133 * 1024 ∧
      125780 < 133 * 1024 ∧ 124824 < 133 * 1024 := by
  norm_num

/-- Concrete budget-three prime `p = (3 * 2^48 + 69) * 2^80 + 1` satisfies
`p > 2^128`, `32 ∣ p - 1`, and `floor(p / 2^128) = 3`. -/
theorem concrete_mu32_prime_budget :
    let p : ℕ := (3 * 2 ^ 48 + 69) * 2 ^ 80 + 1
    2 ^ 128 < p ∧ 32 ∣ (p - 1) ∧ p / 2 ^ 128 = 3 := by
  dsimp
  norm_num

/-- Dimension-four (rate-eighth) upper bound on 32 sites: four distinct
cubics have at most `32 + 6 * 3 = 50` total hits, ruling out four words
with `13` agreements each (`4 * 13 = 52`). -/
theorem rate_eighth_mu32_safety {total : ℕ} (h : total ≤ 32 + 6 * 3) :
    ¬ (4 * 13 ≤ total) := by
  omega

/-- Dimension-four matching construction hit balance: the six pair sets
cover `3 + 3 + 3 + 2 + 2 + 3 = 16` sites, securing `9, 7, 8, 8` hits, and
adding `3, 5, 4, 4` private sites reaches `12` agreements each (`20` errors). -/
theorem rate_eighth_mu32_witness_balance :
    3 + 3 + 3 + 2 + 2 + 3 = (16 : ℕ) ∧
      9 + 3 = (12 : ℕ) ∧ 7 + 5 = (12 : ℕ) ∧
      8 + 4 = (12 : ℕ) ∧ 32 - 12 = (20 : ℕ) := by
  norm_num

/-- Operational suprema fractions: `10 / 32 = 5 / 16` and `20 / 32 = 5 / 8`. -/
theorem operational_suprema :
    (10 : ℚ) / 32 = 5 / 16 ∧ (20 : ℚ) / 32 = 5 / 8 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Mu32ListThresholdLargeCharacteristic
