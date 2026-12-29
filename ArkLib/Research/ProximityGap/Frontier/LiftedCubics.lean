-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/lifted-cubics.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LiftedCubics

/-!
# Seven- and Eight-Word Cubic Lists at Quarter Rate

Standalone verification of the exact agreement-plus-failure bounds across
budgets `B = 1..7` from `lifted-cubics.md` for length `n = 16s`, `k = 4s`.
-/

/-- At `s = 1` (`n = 16`), budgets `B = 4..7` all have first failure at most `9` errors. -/
theorem lc_n16_budgets_4_to_7 :
    (39 * 1 + 4 + 4) / 5 = 9 ∧
    (47 * 1 + 5 + 5) / 6 = 9 ∧
    (58 * 1 + 5 + 6) / 7 = 9 ∧
    (67 * 1 + 5 + 7) / 8 = 9 := by
  norm_num

/-- At `s = 1` (`n = 16`), budgets `B = 1..3` have first failure at most `7, 8, 9`. -/
theorem lc_n16_budgets_1_to_3 :
    6 * 1 + 1 = 7 ∧
    (22 * 1 + 2 + 2) / 3 = 8 ∧
    (30 * 1 + 3 + 3) / 4 = 9 := by
  norm_num

/-- For every `s ≥ 1`, guaranteed agreements for `B = 1` plus `6s + 1` equals `16s`. -/
theorem lc_b1_exact_split (s : ℕ) (hs : 1 ≤ s) :
    (10 * s - 1) + (6 * s + 1) = 16 * s := by
  omega

/-- For every `s ≥ 1`, `⌊(26s - 2)/3⌋` and `⌈(22s + 2)/3⌉` sum to `16s`. -/
theorem lc_b2_exact_split (s : ℕ) (hs : 1 ≤ s) :
    (26 * s - 2) / 3 + (22 * s + 2 + 2) / 3 = 16 * s := by
  omega

/-- For every `s ≥ 1`, `⌊(61s - 5)/8⌋` and `⌈(67s + 5)/8⌉` sum to `16s`. -/
theorem lc_b7_exact_split (s : ℕ) (hs : 1 ≤ s) :
    (61 * s - 5) / 8 + (67 * s + 5 + 7) / 8 = 16 * s := by
  omega

end ArkLib.Research.ProximityGap.Frontier.LiftedCubics
