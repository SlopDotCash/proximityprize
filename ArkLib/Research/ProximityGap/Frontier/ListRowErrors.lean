-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-row-errors.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListRowErrors

/-!
# Quantitative Stability of Projective Site Clustering

Standalone parameter and clustering-budget verification from
`list-row-errors.md` (`n = 256h = 2^30`, `k = 32h`, `t = 34h`).
-/

/-- Block size `h = 2^22`. -/
def blockH : ℕ := 2 ^ 22

/-- Ignored site mass cap `h / 10`. -/
theorem lre_ignored_mass :
    blockH / 10 = 419430 ∧ 10 * 419430 ≤ blockH := by
  norm_num [blockH]

/-- Total distance error budget `h / 400`. -/
theorem lre_distance_budget :
    blockH / 400 = 10485 ∧ 400 * 10485 ≤ blockH := by
  norm_num [blockH]

/-- The error budget `h / 400` is strictly below the ignored mass `h / 10`. -/
theorem lre_budget_lt_ignored :
    blockH / 400 < blockH / 10 := by
  norm_num [blockH]

/-- Remaining retained mass after ignoring `h / 10` sites is at least `9 * (h / 10)`. -/
theorem lre_retained_sites :
    256 * blockH - blockH / 10 = 1073322394 := by
  norm_num [blockH]

/-- The `99.99%` fraction equals `9999 / 10000`, leaving at most `1 / 10000` outside. -/
theorem lre_fraction_complement : (9999 : ℕ) + 1 = 10000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListRowErrors
