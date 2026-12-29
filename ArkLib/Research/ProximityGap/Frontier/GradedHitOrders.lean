/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Hit Orders

Exact quarter-rate graded hit-order constants, moment-threshold checks, and
two-part complement inequalities from
`docs/research/proximity-gap/graded-hit-orders.md`.

Main results:
- `gho_params`: exact constants `n = 2^30`, `k = 2^28`, `D = k - 1`,
  `A0 = 474340000`, `A1 = 474345000`, and `D < A0 < A1 < n`.
- `gho_moment_scale`: `Q = 0.1953` written in ten-thousandths satisfies
  `0 < 1953 < 10000` and `1953 < 2000` (strictly below `0.2`).
- `gho_gamma_range`: for every `A` in `[474340000, 474345000]`,
  `gamma = A - D + 4` satisfies `205904549 <= gamma <= 205909549`.
- `gho_two_part_split`: dichotomy `Delta + gamma <= sum g + U` vs
  `sum g + U < Delta + gamma`.
- `gho_empty_cost`: when a sublist has size `0`, the population charge is `0`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact quarter-rate graded hit-order constants. -/
theorem gho_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    n = 4 * k ∧ D = 268435455 ∧ D < 474340000 ∧
      474340000 < 474345000 ∧ 474345000 < n := by
  norm_num

/-- Scaled moment threshold `Q = 0.1953` lies strictly between `0` and `0.2`. -/
theorem gho_moment_scale :
    0 < 1953 ∧ 1953 < 2000 ∧ 2000 < 10000 := by
  decide

/-- Range of `gamma = A - D + 4` across `A in [474340000, 474345000]`. -/
theorem gho_gamma_range (A : ℕ) (h0 : 474340000 ≤ A) (h1 : A ≤ 474345000) :
    let D : ℕ := 2 ^ 28 - 1
    let gamma : ℕ := A - D + 4
    205904549 ≤ gamma ∧ gamma ≤ 205909549 := by
  dsimp only
  omega

/-- Exact dichotomy between high-contact words (2) and their complement. -/
theorem gho_two_part_split (Delta gamma sumG U : ℕ) :
    Delta + gamma ≤ sumG + U ∨ sumG + U < Delta + gamma := by
  omega

/-- Trivial empty-sublist charge check. -/
theorem gho_empty_cost (c : ℕ) :
    c * 0 = 0 := by
  simp

end ArkLib.Research.ProximityGap.Frontier
