/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Clipping the Third Derivative in the List Certificate

Exact bracket, gain, and example-profile checks from `staircase-lists.md`
at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.StaircaseLists

/-- All eight staircase bracket intervals (`P <= p < 2^255` and
`2^255 <= p < 2^256`) are nonempty, and the upper-range floors strictly
exceed the lower-range floors. -/
theorem staircase_brackets_valid :
    ((344871287 : ℕ) ≤ 524287991 ∧ 344938524 ≤ 524288000 ∧ 344871287 < 344938524) ∧
      ((591291302 : ℕ) ≤ 794820609 ∧ 591366766 ≤ 794820609 ∧ 591291302 < 591366766) ∧
      ((753992956 : ℕ) ≤ 931135489 ∧ 754062227 ≤ 931135489 ∧ 753992956 < 754062227) ∧
      ((860761349 : ℕ) ≤ 1002438657 ∧ 860825113 ≤ 1002438657 ∧ 860761349 < 860825113) := by
  norm_num

/-- Total first-failure floor gains across the four rates in each range. -/
theorem floor_gain_totals :
    18506 + 37436 + 29389 + 35171 = (120502 : ℕ) ∧
      19430 + 20809 + 30533 + 40248 = (111020 : ℕ) := by
  norm_num

/-- Example half-rate profile check: `m = 105`, `W = 59`, `v = 141`,
`c = floor(W / 3) = 19`, and last order-three degree `H(18) - 18 = 122`. -/
theorem example_profile_check :
    (59 : ℕ) / 3 = 19 ∧ 140 - 18 = (122 : ℕ) ∧ 141 - 18 = (123 : ℕ) := by
  norm_num

/-- Check `D * v < m * A` for the example half-rate profile at
`n = 2^30`, `k = 2^29`, `D = k - 1`, `A = n - 344871286`. -/
theorem example_profile_positive_height :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := n - 344871286
    D * 141 < 105 * A := by
  norm_num

/-- The smallest reported dimension surplus `67976527` is strictly positive. -/
theorem smallest_surplus_positive :
    (0 : ℕ) < 67976527 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.StaircaseLists
