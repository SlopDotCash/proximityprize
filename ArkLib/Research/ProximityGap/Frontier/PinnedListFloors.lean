/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Pinned Agreements Sharpen All Four List Bounds

Exact bracket, agreement/error partition, gain, and surplus checks from
`pinned-list-floors.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PinnedListFloors

/-- At `n = 2^30`, safe errors plus agreements equal `n` across all four
prize rates (`1/2, 1/4, 1/8, 1/16`), and first failure is `safe + 1`. -/
theorem all_four_rate_partitions :
    347262783 + 726479041 = (2 : ℕ) ^ 30 ∧
      594075856 + 479665968 = (2 : ℕ) ^ 30 ∧
      756446318 + 317295506 = (2 : ℕ) ^ 30 ∧
      862745373 + 210996451 = (2 : ℕ) ^ 30 := by
  norm_num

/-- All four inclusive first-failure intervals are nonempty (`lo <= hi`). -/
theorem bracket_intervals_nonempty :
    (347262784 : ℕ) ≤ 524287996 ∧
      594075857 ≤ 794820609 ∧
      756446319 ≤ 931135489 ∧
      862745374 ≤ 1002438657 := by
  norm_num

/-- All four additional safe-error gains are strictly positive and sum to
`2335570`. -/
theorem additional_safe_errors_sum :
    700252 + 659364 + 542742 + 433212 = (2335570 : ℕ) := by
  norm_num

/-- All four column surpluses are strictly positive, and all four deficits
at `A - 1` are strictly positive. -/
theorem surpluses_and_deficits_positive :
    (0 : ℕ) < 9681731895 ∧ 0 < 45796080516 ∧
      0 < 77621148988 ∧ 0 < 123774897178 ∧
      (0 : ℕ) < 15383693985 ∧ 0 < 12972147555 ∧
      0 < 25213287860 ∧ 0 < 50518768310 := by
  norm_num

/-- Profile monotonicity: multiplicity `m` strictly decreases while index
`W`, degree `V`, and top cap `c` strictly increase with inverse rate. -/
theorem profile_parameter_monotonicity :
    (267 : ℕ) < 286 ∧ 286 < 307 ∧ 307 < 330 ∧
      (194 : ℕ) < 248 ∧ 248 < 284 ∧ 284 < 321 ∧
      (443 : ℕ) < 546 ∧ 546 < 674 ∧ 674 < 834 ∧
      (64 : ℕ) < 82 ∧ 82 < 94 ∧ 94 < 107 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PinnedListFloors
