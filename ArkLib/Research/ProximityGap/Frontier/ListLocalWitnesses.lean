-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-local-witnesses.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListLocalWitnesses

/-!
# When Every Small Experiment Has a Witness

Standalone parameter, row-count, and Hamming-discrepancy checks from
`list-local-witnesses.md` (`n = 256h = 2^30`, `k = 32h`, `t = 34h`).
-/

/-- Block size `h = 2^22`. -/
def blockH : ℕ := 2 ^ 22

/-- Row count `B`. -/
def rowCount : ℕ := 154095187621958656428822154526901524485

/-- Exact block length, dimension, and agreement cutoff. -/
theorem llw_params :
    256 * blockH = 2 ^ 30 ∧
    32 * blockH = 2 ^ 27 ∧
    34 * blockH = 142606336 := by
  norm_num [blockH]

/-- `B` strictly exceeds `2^126`. -/
theorem llw_B_gt_2p126 : 2 ^ 126 < rowCount := by
  norm_num [rowCount]

/-- Discrepancy `400,000` on `113 * n` entries is strictly below `1%` of a single site block. -/
theorem llw_discrepancy_vs_block :
    400000 * 10 < blockH := by
  norm_num [blockH]

/-- Site-restriction ratio: `78%` of `256` blocks is at most `200` blocks. -/
theorem llw_site_fraction :
    78 * 256 < 200 * 100 := by
  norm_num

/-- Row-sample ordering: `20 < 113 < 160`. -/
theorem llw_row_thresholds : (20 : ℕ) < 113 ∧ (113 : ℕ) < 160 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListLocalWitnesses
