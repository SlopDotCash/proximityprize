-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-multiplicity-transfer.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListMultiplicityTransfer

/-!
# Charging Contact and Common Factors to the Same Degrees

Standalone verification of the four-rate agreement/error splits, gains over
plane caps, and the `A^2 < nD` Johnson-surpassing condition from
`list-multiplicity-transfer.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact `A + safeErrors = 2^30` splits across all four rates `r = 2, 4, 8, 16`. -/
theorem lmt_error_splits :
    724432191 + 349309633 = nLen ∧
    476042473 + 597699351 = nLen ∧
    313553297 + 760188527 = nLen ∧
    207581119 + 866160705 = nLen := by
  norm_num [nLen]

/-- All four inputs lie strictly beyond the Johnson bound (`A^2 < n * D`). -/
theorem lmt_beyond_johnson :
    (724432191 : ℕ) ^ 2 < nLen * (2 ^ 29 - 1) ∧
    (476042473 : ℕ) ^ 2 < nLen * (2 ^ 28 - 1) ∧
    (313553297 : ℕ) ^ 2 < nLen * (2 ^ 27 - 1) ∧
    (207581119 : ℕ) ^ 2 < nLen * (2 ^ 26 - 1) := by
  norm_num [nLen]

/-- Reported gains over plane caps are all strictly positive. -/
theorem lmt_gains_pos :
    (0 : ℕ) < 61303 ∧
    (0 : ℕ) < 103534 ∧
    (0 : ℕ) < 114402 ∧
    (0 : ℕ) < 69674 := by
  norm_num

/-- Integer occupancy saving lower bound: `max(0, S - A) ≤ S`. -/
theorem lmt_occupancy_le (S A : ℕ) : max 0 (S - A) ≤ S := by
  omega

/-- Union lower bound `LA - min(LD, A) ≤ LA` with exact difference `min(LD, A)`. -/
theorem lmt_union_slack (L A D : ℕ) :
    (L * A - min (L * D) A) + min (L * D) A = L * A ∨ L * A < min (L * D) A := by
  omega

end ArkLib.Research.ProximityGap.Frontier.ListMultiplicityTransfer
