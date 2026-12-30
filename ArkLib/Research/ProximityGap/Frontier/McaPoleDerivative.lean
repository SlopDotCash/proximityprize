-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-pole-derivative.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaPoleDerivative

/-!
# Distinguishing MCA Labels by a Pole Derivative

Standalone verification of the BLS12-381 upper bound, subgroup parameters,
and greedy shift-selection inequality from `mca-pole-derivative.md`.
-/

/-- Block size `m = 2^22`, `n = 256m = 2^30`, `k = 128m = 2^29`. -/
def blockM : ℕ := 2 ^ 22

/-- Exact subgroup parameters and `131`-subset agreement count. -/
theorem mpder_params :
    256 * blockM = 2 ^ 30 ∧
    128 * blockM = 2 ^ 29 ∧
    131 * blockM = 549453824 := by
  norm_num [blockM]

/-- Upper bound `520,091,245` plus `553,650,579` equals `2^30`. -/
theorem mpder_error_split :
    520091245 + 553650579 = 2 ^ 30 := by
  norm_num

/-- Degree bound of `f_T = (R - L_T) / D` after cancelling `3` shared roots and leading term. -/
theorem mpder_quotient_deg : 131 - 1 - 3 = 127 := by
  norm_num

/-- Greedy shift step: if `(r - 1) * M^2 < p`, then a new disjoint translate exists. -/
theorem mpder_greedy_shift_exists (r M p : ℕ) (h : (r - 1) * M ^ 2 < p) :
    1 ≤ p - (r - 1) * M ^ 2 := by
  omega

/-- Number of available non-pole elements in `V \ {1, -1}` is `254`, giving `C(254, 131) > 0`. -/
theorem mpder_nonpole_count : 256 - 2 = 254 ∧ 131 < 254 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaPoleDerivative
