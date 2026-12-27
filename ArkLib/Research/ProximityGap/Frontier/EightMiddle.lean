/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Linear weight-eight factors at 722,800,000 agreements (`eight-middle.md`)

Standalone Mathlib-only formalization of the parameter identities (`γ = A - D + 4 = 185929093`,
`85 = 5 * 17`, `2720 = 85 * 32`), the five table centre/grade/price checks (`d ∈ [21, 25]`), the
signed-comparison slope positivity bounds, and the population/floor ordering from
`docs/research/proximity-gap/eight-middle.md`:

1. **`eight_middle_params`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`, `A = 722800000`:
   - `A - D + 4 = 185929093`,
   - `5 * 17 = 85`,
   - `85 * 32 = 2720`,
   - `A - 722000000 = 800000`.
2. **`eight_middle_centres_and_grades`:** for each `(d, j, wg, α)` in
   `{(21, 16, 63, 42607), (22, 17, 66, 41544), (23, 17, 85, 39909), (24, 18, 88, 38967),
   (25, 19, 75, 39526)}`, verifies `j = (3 * d + 2) / 4`, `3 * d ≤ wg`, `wg ≤ 3 * d + 16`, and
   `(α + 1) * (d + 8) < 2517750 + j * α`.
3. **`eight_middle_signed_slope`:** for `b α Z Z' : ℝ` with `α ≤ Z' / (Z - Z')`,
   `0 < Z - Z'`, and `α < b`, proves `0 ≤ Z' - α * (Z - Z')` and `0 < (b - α) * (Z - Z')`.
4. **`eight_middle_floor_and_pop`:** verifies strict monotonicity of the five floors
   `6292 < 36085 < 205535 < 269020 < 310913` and `215783627440885858516174893062186666 < 2 ^ 128`.

This file does NOT formalize the triangular rank differences, the 85-grade/2720-contact scan,
the primary reduction, or `scripts/probes/fourth_order_lists/eight_middle.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.EightMiddle

/-! ### 1. Exact parameters and grade/contact counts -/

theorem eight_middle_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722800000
    A - D + 4 = 185929093 ∧
    5 * 17 = 85 ∧
    85 * 32 = 2720 ∧
    A - 722000000 = 800000 ∧
    D < A ∧ A < n := by
  norm_num

/-! ### 2. Table centres, worst grades, and positivity `b > (α + 1)(d + 8)` -/

theorem eight_middle_centres_and_grades :
    let m : ℕ := 2517750
    (16 = (3 * 21 + 2) / 4 ∧ 3 * 21 ≤ 63 ∧ 63 ≤ 3 * 21 + 16 ∧
      (42607 + 1) * (21 + 8) < m + 16 * 42607) ∧
    (17 = (3 * 22 + 2) / 4 ∧ 3 * 22 ≤ 66 ∧ 66 ≤ 3 * 22 + 16 ∧
      (41544 + 1) * (22 + 8) < m + 17 * 41544) ∧
    (17 = (3 * 23 + 2) / 4 ∧ 3 * 23 ≤ 85 ∧ 85 ≤ 3 * 23 + 16 ∧
      (39909 + 1) * (23 + 8) < m + 17 * 39909) ∧
    (18 = (3 * 24 + 2) / 4 ∧ 3 * 24 ≤ 88 ∧ 88 ≤ 3 * 24 + 16 ∧
      (38967 + 1) * (24 + 8) < m + 18 * 38967) ∧
    (19 = (3 * 25 + 2) / 4 ∧ 3 * 25 ≤ 75 ∧ 75 ≤ 3 * 25 + 16 ∧
      (39526 + 1) * (25 + 8) < m + 19 * 39526) := by
  norm_num

/-! ### 3. Signed-comparison excess and agreement slope signs -/

theorem eight_middle_signed_slope (b α Z Z' : ℝ)
    (hZ : 0 < Z - Z') (hαZ : α ≤ Z' / (Z - Z')) (hbα : α < b) :
    0 ≤ Z' - α * (Z - Z') ∧ 0 < (b - α) * (Z - Z') := by
  have h1 : α * (Z - Z') ≤ Z' := (le_div_iff₀ hZ).mp hαZ
  exact ⟨by linarith, mul_pos (by linarith) hZ⟩

/-! ### 4. Monotonicity of reported floors and population sanity bound -/

theorem eight_middle_floor_and_pop :
    6292 < 36085 ∧
    36085 < 205535 ∧
    205535 < 269020 ∧
    269020 < 310913 ∧
    215783627440885858516174893062186666 < 2 ^ 128 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.EightMiddle
