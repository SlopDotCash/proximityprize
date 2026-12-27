/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# All-grid compression of difference-root sets (`list-root-cover.md`)

Standalone Mathlib-only formalization of the adjacent-pair matching threshold, the weighted hit
thresholds `T` for both table rows, the population cap formulas (`11724186965790` and
`254483254504031`), and the characteristic/rate checks at `n = 2 ^ 30` from
`docs/research/proximity-gap/list-root-cover.md`:

1. **`list_root_cover_matching_bound`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`,
   `A = 722281590`:
   - `3 * A - n - D = 556232035`,
   - `n / 200 = 5368709`,
   - `n / 2 < 3 * A - n - D`,
   - `n / 2 + 2 * (n / 200) < 3 * A - n - D`.
2. **`list_root_cover_weighted_hit`:** verifies `T = r * A - (r - t) * (n / 2 + e) / 2` for both
   table rows:
   - `(e, r, t) = (0, 152, 96)` gives `94754416144`,
   - `(e, r, t) = (5368709, 695, 448)` gives `435019111857`.
3. **`list_root_cover_pop_caps`:** verifies the integer floor of
   `2*b*v - v^2 + b + D*(4*b*v - 2*b - 2*v^2) + v*(n - D)/(A - D)` equals:
   - `11724186965790` at `(b, v) = (176, 35)`,
   - `254483254504031` at `(b, v) = (811, 163)`,
   and both are strictly bounded by `10919 * n` and `237006 * n`, respectively.
4. **`list_root_cover_char_checks`:** verifies `T + 1 < 2 ^ 128`, `2 * b ^ 3 + 2 < 2 ^ 128` for
   both rows, and `10919 < 237006`.

This file does NOT formalize the first-order interpolation rank certificate `C(m, v)`, the
normalized curve count, the greedy root-set separation, or
`scripts/probes/probe_list_root_cover.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListRootCover

/-! ### 1. Matching condition at `e = 0` and `e = ⌊n / 200⌋` -/

theorem list_root_cover_matching_bound :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722281590
    3 * A - n - D = 556232035 ∧
    n / 200 = 5368709 ∧
    n / 2 < 3 * A - n - D ∧
    n / 2 + 2 * (n / 200) < 3 * A - n - D := by
  norm_num

/-! ### 2. Weighted hit thresholds `T` for both rows -/

theorem list_root_cover_weighted_hit :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 722281590
    152 * A - (152 - 96) * (n / 2 + 0) / 2 = 94754416144 ∧
    695 * A - (695 - 448) * (n / 2 + 5368709) / 2 = 435019111857 := by
  norm_num

/-! ### 3. Exact population caps and `n`-multiples -/

theorem list_root_cover_pop_caps :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722281590
    let cap (b v : ℕ) : ℕ :=
      2 * b * v - v ^ 2 + b + D * (4 * b * v - 2 * b - 2 * v ^ 2) + v * (n - D) / (A - D)
    cap 176 35 = 11724186965790 ∧
    cap 811 163 = 254483254504031 ∧
    11724186965790 ≤ 10919 * n ∧
    254483254504031 ≤ 237006 * n := by
  norm_num

/-! ### 4. Characteristic bounds against `2 ^ 128` -/

theorem list_root_cover_char_checks :
    94754416144 + 1 < 2 ^ 128 ∧
    2 * 176 ^ 3 + 2 < 2 ^ 128 ∧
    435019111857 + 1 < 2 ^ 128 ∧
    2 * 811 ^ 3 + 2 < 2 ^ 128 ∧
    10919 < 237006 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListRootCover
