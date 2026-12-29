/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Grade Refund Quarter

Exact quarter-rate grade-refund parameters, stopped-chain order identities,
and grade-window bounds from `docs/research/proximity-gap/grade-refund-quarter.md`.

Main results:
- `grq_params`: exact constants `n = 2^30`, `k = 2^28`, `D = k - 1`,
  `A = 474080854`, `gamma = A - D + 4 = 205645403`, safe error count
  `n - A = 599660970`, and first-failure lower bound `599660971`.
- `grq_grade_range`: for `(d, w) = (24, 12)` and `x <= 12`, the grade
  `mu = 24 + 4 * x` satisfies `24 <= mu <= 72`.
- `grq_order_step`: exact truncated-subtraction step
  `(13854000 - (132000 + j) * g) - g = 13854000 - (132000 + (j + 1)) * g`.
- `grq_width_step`: over `ℤ`, `L_j - Delta = L_{j+1} + gamma` where
  `L_j = 13854000 * A - (132000 + j) * (X - 12)` and `X = Delta + gamma + 12`.
- `grq_step_caps_nonneg`: for `J = 100000` and `j <= J`, all four shifted caps
  `(W - 12*j, v - 24*j, c - 2*j, C - 72*j)` remain strictly positive.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact quarter-rate grade-refund constants and gain `15646`. -/
theorem grq_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A : ℕ := 474080854
    let gamma : ℕ := A - D + 4
    n = 4 * k ∧ D = 268435455 ∧ gamma = 205645403 ∧
      n - A = 599660970 ∧ n - A + 1 = 599660971 ∧ (0 : ℕ) < 15646 := by
  norm_num

/-- Actual grade `24 + 4 * x` lies in `[24, 72]` whenever `x <= 12`. -/
theorem grq_grade_range (x : ℕ) (hx : x ≤ 12) :
    24 ≤ 24 + 4 * x ∧ 24 + 4 * x ≤ 72 := by
  omega

/-- Exact local order step under division by `G`. -/
theorem grq_order_step (j g : ℕ) :
    (13854000 - (132000 + j) * g) - g = 13854000 - (132000 + (j + 1)) * g := by
  rw [Nat.sub_sub]
  congr 1
  ring

/-- Exact global width identity `L_j - Delta = L_{j+1} + gamma` over `ℤ`. -/
theorem grq_width_step (A Delta gamma j : ℤ) :
    let X : ℤ := Delta + gamma + 12
    let Lj : ℤ := 13854000 * A - (132000 + j) * (X - 12)
    let Lj1 : ℤ := 13854000 * A - (132000 + (j + 1)) * (X - 12)
    Lj - Delta = Lj1 + gamma := by
  dsimp only
  ring

/-- All four shifted support caps stay strictly positive through `j <= J = 100000`. -/
theorem grq_step_caps_nonneg (j : ℕ) (hj : j ≤ 100000) :
    12 * j < 12060000 ∧ 24 * j < 21193791 ∧
    2 * j < 2050000 ∧ 72 * j < 57864000 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
