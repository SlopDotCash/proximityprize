/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A single excess threshold for the half-rate retained factor (`deep-cubic-half.md`)

Standalone Mathlib-only formalization of the `5 * (γ + E) - 12 * D = 209533` slope margin,
the variance positivity checks `Q - (t / n) ^ 2 > 0` for all three agreement counts, the
monotonicity of the reported table floors, and the population charge dominance inequalities from
`docs/research/proximity-gap/deep-cubic-half.md`:

1. **`deep_cubic_params`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`, `t = 723200000`,
   `γ = t - D + 4`, `E = 1102203000`:
   - `5 * (γ + E) - 12 * D = 209533`,
   - `0 < 209533`,
   - `3 * 16 = 48`.
2. **`deep_cubic_variance_margin`:** verifies for `n = 2 ^ 30`, `D = 2 ^ 29 - 1`,
   `Q = 45402 / 100000`, `U = 7400000`, and all `t ∈ {723200000, 723210000, 723225000}`:
   `(t : ℚ) ^ 2 / (n : ℚ) ^ 2 < Q` and `D < t - U`.
3. **`deep_cubic_table_monotonicity`:** verifies monotonicity across the three rows:
   - dual floors: `6653811 < 6682824 < 6702166`,
   - large excess: `2612 < 12413 < 27115`,
   - non-tight: `7226 < 17027 < 31728`,
   - weighted tight: `5050 < 11436 < 21016`,
   - light: `2206870 < 2216870 < 2231870`,
   - `233 < 547`.
4. **`deep_cubic_charges`:** verifies:
   - `2 * 150475408867067880977008061793313757 + 13 < 601901635468271523908032247173255026`,
   - `601901635468271523908032247173255026 < 602753255654021009871739180639129458`.

This file does NOT formalize the 46-row hit-moment LP certificate, the 233 partitions / 547 local
cases, the stopped moment test, or `scripts/probes/fourth_order_lists/deep_cubic_half.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DeepCubicHalf

/-! ### 1. Excess slope margin `5 * (γ + E) - 12 * D = 209533` -/

theorem deep_cubic_params :
    let D : ℕ := 2 ^ 29 - 1
    let t : ℕ := 723200000
    let γ : ℕ := t - D + 4
    let E : ℕ := 1102203000
    5 * (γ + E) - 12 * D = 209533 ∧
    0 < 209533 ∧
    3 * 16 = 48 := by
  norm_num

/-! ### 2. Variance positivity `Q - (t / n)^2 > 0` across all three runs -/

theorem deep_cubic_variance_margin :
    let n : ℚ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let Q : ℚ := 45402 / 100000
    ((723200000 : ℚ) ^ 2 / n ^ 2 < Q ∧ D < 723200000 - 7400000) ∧
    ((723210000 : ℚ) ^ 2 / n ^ 2 < Q ∧ D < 723210000 - 7400000) ∧
    ((723225000 : ℚ) ^ 2 / n ^ 2 < Q ∧ D < 723225000 - 7400000) := by
  norm_num

/-! ### 3. Monotonicity of reported floors and case counts -/

theorem deep_cubic_table_monotonicity :
    (6653811 < 6682824 ∧ 6682824 < 6702166) ∧
    (2612 < 12413 ∧ 12413 < 27115) ∧
    (7226 < 17027 ∧ 17027 < 31728) ∧
    (5050 < 11436 ∧ 11436 < 21016) ∧
    (2206870 < 2216870 ∧ 2216870 < 2231870) ∧
    233 < 547 := by
  norm_num

/-! ### 4. Population charge dominance -/

theorem deep_cubic_charges :
    let cSmall : ℕ := 150475408867067880977008061793313757
    let cLarge : ℕ := 601901635468271523908032247173255026
    let cTot : ℕ := 602753255654021009871739180639129458
    2 * cSmall + 13 < cLarge ∧ cLarge < cTot := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.DeepCubicHalf
