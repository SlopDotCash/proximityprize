/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Rate-One-Eighth Threshold at Determinant Equality

Exact threshold, Möbius-bound, and predecessor-ceiling checks from
`saturated-three-head-threshold.md` at `n = 2^30`, `k = n / 8`, `d = k - 1`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.SaturatedThreeHeadThreshold

/-- At `n = 2^30`, `k = n / 8`, `d = k - 1`, `e = 626349397`, `t = n - e`,
determinant equality holds: `3 * (t - 1) = n + 2 * d`, and the bad-label
count is `3 * (e + 1) = 1879048194`. -/
theorem determinant_equality_step :
    let n := (2 : ℕ) ^ 30
    let k := n / 8
    let d := k - 1
    let e := 626349397
    let t := n - e
    3 * (t - 1) = n + 2 * d ∧ 3 * (e + 1) = 1879048194 := by
  norm_num

/-- Predecessor noncollinear deficit ceiling: at `e = 626349396`,
`2 * (e + 1) + 1 + floor(e / 4) = 1409286144`. -/
theorem predecessor_noncollinear_ceiling :
    let e := (626349396 : ℕ)
    2 * (e + 1) + 1 + e / 4 = 1409286144 := by
  norm_num

/-- Elementary Möbius-graph bound at `(A, B, C, T) = (32768, 128, 128, 8192)`:
`A * B * C > T * (A + T - 1)`, per-pair bound is `33292291`, and three pairs
consume `99876873 < c = k - 4`. -/
theorem mobius_elementary_bound_check :
    let n := (2 : ℕ) ^ 30
    let k := n / 8
    let A := 32768
    let B := 128
    let C := 128
    let T := 8192
    T * (A + T - 1) < A * B * C ∧
      (A - 1 + n * (B + C - 2)) / T = 33292291 ∧
      3 * 33292291 < k - 4 := by
  norm_num

/-- Weighted-derivative Möbius bound at `(1322342, 1621, 812, 659139)`:
`D * (A + 2 * (D - 1)) < A * B * C` and per-pair count is `3960117`. -/
theorem mobius_stronger_bound_check :
    let n := (2 : ℕ) ^ 30
    let A := 1322342
    let B := 1621
    let C := 812
    let D := 659139
    D * (A + 2 * (D - 1)) < A * B * C ∧
      (A - 1 + n * (C - 1) + n * (B - 1)) / D = 3960117 := by
  norm_num

/-- All seven collinear ceilings for `j = 0..6` are strictly below the
noncollinear ceiling `1409286144`. -/
theorem collinear_caps_below_noncollinear :
    (276008574 : ℕ) < 1409286144 ∧
      796357971 < 1409286144 ∧
      1352707368 < 1409286144 ∧
      1393186602 < 1409286144 ∧
      1360187344 < 1409286144 ∧
      1306400417 < 1409286144 ∧
      1073744283 < 1409286144 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SaturatedThreeHeadThreshold
