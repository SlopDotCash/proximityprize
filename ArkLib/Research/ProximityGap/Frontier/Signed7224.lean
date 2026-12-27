/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Signed comparisons at 722,400,000 hits (`signed-7224.md`)

Standalone Mathlib-only verification of the parameters, grade ranges, quoted table consistency,
and no-singleton partition count of `15` from `docs/research/proximity-gap/signed-7224.md`:

1. **`signed_7224_params_and_grades`:** verifies at `n = 2^30`, `k = 2^29`, `D = k - 1`,
   `A = 722400000`:
   - `γ = A - D + 4 = 185529093`,
   - `722400000 - 722000000 = 400000` and `320000 * 400000 = 128000000000`,
   - grade lower/upper bounds for `r = 8` (`16` ones: `88`), `r = 5` (`4` fives: `85`),
     and `r = 10` (`sum = 15`: `95`),
   - for `(w, d) = (10, 25)`: `max (3 * d) 95 = 95 ≤ 3 * d + 2 * w = 95` (covering grades `94, 95`),
   - for `(w, d) = (9, 24)`: `3 * d = 72` and `3 * d + 2 * w = 90`.
2. **`signed_7224_quoted_table_checks`:** checks the quoted comparison counts sum to
   `32 + 0 + 20 + 98 + 330 = 480`, all 4 nonempty minimum rounded margins are positive, and
   compares the quoted `q = 1` and `q = 2` upper bounds at `w = 10`:
   `2 * 3483333523781768938314996249002120584 - 6966667047563537876629992498004241117 = 51`
   (and `7757159263955670273527207422825267248 > 6966667047563537876629992498004241117`).
3. **`partitions_15_no_singletons_count`:** using a structurally recursive counter
   `partCountGe2 maxPart rem`, verifies `partCountGe2 15 15 = 41` partitions of `15` with all
   parts `≥ 2` (matching `p(15) - p(14) = 176 - 135 = 41`).

This file does NOT formalize the replay of `1,208` partitions and `567,386` local states, the
`108` signed price rows in `scripts/probes/fourth_order_lists/signed_7224.json`, the population
upper bounds (quoted literals), or `scripts/probes/fourth_order_lists/signed_7224.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Signed7224

/-! ### 1. Parameters, displacement shift, and grade intervals -/

theorem signed_7224_params_and_grades :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722400000
    let γ : ℕ := A - D + 4
    k = n / 2 ∧
    γ = 185529093 ∧
    A - 722000000 = 400000 ∧
    320000 * 400000 = 128000000000 ∧
    3 * (8 + 16 * 1) + 2 * 8 = 88 ∧
    3 * (5 + 4 * 5) + 2 * 5 = 85 ∧
    3 * (10 + 15) + 2 * 10 = 95 ∧
    max (3 * 25) (3 * (10 + 15) + 2 * 10) = 95 ∧
    94 ≤ 3 * 25 + 2 * 10 ∧ 95 ≤ 3 * 25 + 2 * 10 ∧
    3 * 24 = 72 ∧ 3 * 24 + 2 * 9 = 90 ∧
    88 ≤ 90 ∧ 85 ≤ 90 := by
  norm_num

/-! ### 2. Quoted table consistency checks -/

theorem signed_7224_quoted_table_checks :
    let b9_1 : ℕ := 7757159263955670273527207422825267248
    let b10_1 : ℕ := 3483333523781768938314996249002120584
    let b10_2 : ℕ := 6966667047563537876629992498004241117
    32 + 0 + 20 + 98 + 330 = 480 ∧
    0 < 17288032 ∧ 0 < 51412749 ∧ 0 < 6160726 ∧ 0 < 1314386 ∧
    2 * b10_1 - b10_2 = 51 ∧
    b10_2 < b9_1 := by
  norm_num

/-! ### 3. Exact count of partitions of `15` without singleton parts -/

private def partCountGe2 : ℕ → ℕ → ℕ
  | 0, rem => if rem = 0 then 1 else 0
  | 1, rem => if rem = 0 then 1 else 0
  | m + 2, rem =>
    (List.range (rem / (m + 2) + 1)).foldl
      (fun acc c => acc + partCountGe2 (m + 1) (rem - c * (m + 2))) 0

theorem partitions_15_no_singletons_count :
    partCountGe2 15 15 = 41 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.Signed7224
