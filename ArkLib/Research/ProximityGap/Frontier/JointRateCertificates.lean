/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Joint Caps at the Four Prize Rates

Exact agreement, safe-error, and candidate-floor arithmetic checks from
`joint-rate-certificates.md` at length `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.JointRateCertificates

/-- At length `n = 2^30`, agreements plus candidate first-failure floor
equal `n + 1` across all four prize rates (`1/2, 1/4, 1/8, 1/16`). -/
theorem all_four_rate_partitions :
    725938806 + 347803019 = (2 : ℕ) ^ 30 + 1 ∧
      479063281 + 594678544 = (2 : ℕ) ^ 30 + 1 ∧
      316695773 + 757046052 = (2 : ℕ) ^ 30 + 1 ∧
      210432923 + 863308902 = (2 : ℕ) ^ 30 + 1 := by
  norm_num

/-- Each lower rate's candidate first-failure floor strictly increases
with inverse rate, and the corresponding safe error count is floor minus 1. -/
theorem candidate_floor_strict_order :
    (347803019 : ℕ) < 594678544 ∧
      594678544 < 757046052 ∧
      757046052 < 863308902 := by
  norm_num

/-- The four reported gains over the end-to-end Lean bounds are all
positive and sum to `101791`. -/
theorem reported_gains_sum :
    20137 + 15678 + 24113 + 41863 = (101791 : ℕ) := by
  norm_num

/-- The half-open prefix lengths `775, 943, 1220, 1599` strictly exceed
their corresponding joint caps `152, 194, 231, 271`. -/
theorem prefix_lengths_exceed_caps :
    (152 : ℕ) < 775 ∧ (194 : ℕ) < 943 ∧ (231 : ℕ) < 1220 ∧ (271 : ℕ) < 1599 := by
  norm_num

/-- The lower two rates (`1/8` and `1/16`) have strictly zero tail rank,
so `prefix_rank + tail_rank = prefix_rank`. -/
theorem total_rank_sums :
    131684739521 + 94831221 = (131779570742 : ℕ) ∧
      174736876947 + 69289 = (174736946236 : ℕ) ∧
      262140585147 + 0 = (262140585147 : ℕ) ∧
      409401473708 + 0 = (409401473708 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.JointRateCertificates
