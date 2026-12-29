/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graph Sixteenth

Exact rate-1/16 two-quartic-graph parameters, primary margin, deletion-stage
caps, and minimum-margin positivity from
`docs/research/proximity-gap/graph-sixteenth.md`.

Main results:
- `gs16_params`: exact constants `n = 2^30`, `k = 2^26`, `D = k - 1`,
  `A = 204309249`, `gamma = A - D + 4 = 137200390`, safe error count
  `n - A = 869432575`, and first-failure lower bound `869432576`.
- `gs16_primary_margin`: exact verification of
  `m * A - 398861940503 - 14 * gamma = 72000575` for `m = 1962`.
- `gs16_stage_growth`: strict growth of `(m, W, v, c)` across Primary,
  Middle, Late, and Final stages.
- `gs16_test_margins_pos`: all three reported stage minimum margins
  (Early, Middle, Late) are strictly positive and strictly increasing.
- `gs16_initial_caps`: initial product caps `(396, 187, 27)` satisfy
  `4 * 27 <= 187 <= 4 * 396` and lie strictly below Primary caps.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact rate-1/16 two-quartic-graph constants and gain `1753`. -/
theorem gs16_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 26
    let D : ℕ := k - 1
    let A : ℕ := 204309249
    let gamma : ℕ := A - D + 4
    n = 16 * k ∧ D = 67108863 ∧ gamma = 137200390 ∧
      n - A = 869432575 ∧ n - A + 1 = 869432576 ∧ (0 : ℕ) < 1753 := by
  norm_num

/-- Exact primary margin `m * A - 398861940503 - 14 * gamma = 72000575`. -/
theorem gs16_primary_margin :
    let A : ℕ := 204309249
    let gamma : ℕ := A - (2 ^ 26 - 1) + 4
    1962 * A - 398861940503 - 14 * gamma = 72000575 := by
  norm_num

/-- Strict monotonicity of `(m, W, v, c)` across Primary, Middle, Late, and Final stages. -/
theorem gs16_stage_growth :
    (1962 < 10805 ∧ 10805 < 240000 ∧ 240000 < 700000000) ∧
    (2813 < 15441 ∧ 15441 < 351120 ∧ 351120 < 1023538971) ∧
    (5943 < 33166 ∧ 33166 < 730658 ∧ 730658 < 2131500000) ∧
    (414 < 2135 ∧ 2135 < 51480 ∧ 51480 < 150120313) := by
  decide

/-- All three reported minimum margins (Early, Middle, Late) are strictly positive and ordered. -/
theorem gs16_test_margins_pos :
    (0 : ℕ) < 473662467492479525475 ∧
    (473662467492479525475 : ℕ) < 245616657617342852270616953 ∧
    (245616657617342852270616953 : ℕ) < 1952933847546440046353988905765664 := by
  norm_num

/-- Initial squarefree product caps `(396, 187, 27)` satisfy `4*q <= w <= 4*d` below Primary. -/
theorem gs16_initial_caps :
    4 * 27 ≤ 187 ∧ 187 ≤ 4 * 396 ∧
    396 < 5943 ∧ 187 < 2813 ∧ 27 < 414 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
