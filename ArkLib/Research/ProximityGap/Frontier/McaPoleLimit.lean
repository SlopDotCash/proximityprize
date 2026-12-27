/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Limit of the constant-seven mask count (`mca-pole-limit.md`)

Standalone Mathlib-only verification of the pattern-count cap, quoted mask-weight comparisons,
and cost-six split classification from `docs/research/proximity-gap/mca-pole-limit.md`:

1. **`gain_pattern_cap`:** for any `k, m : ℕ` with `0 < k`, `k * m ≤ 2 ^ k` implies `m ≤ 2 ^ k / k`;
   at `k = 21`, verifies `2 ^ 21 / 21 = 99864` (`21 * 99864 ≤ 2 ^ 21 < 21 * 99865`).
2. **`mca_pole_limit_quoted_bounds`:** verifies on quoted literals from `mca-pole-limit.md`:
   - `84725112030084137860166271165155287784580 < 256 * 2 ^ 128`,
   - `371426813833847172186566399503011840 < 602279437541889320413763297373968384`.
3. **`cost_six_splits`:** verifies that the six listed cost-six triples
   `[(0, 0, 6), (0, 2, 4), (0, 3, 3), (1, 0, 5), (1, 1, 4), (1, 2, 3)]` are pairwise distinct
   and each satisfies `diff + left + right = 6` and `left ≤ right` (up to reflection).

This file does NOT formalize the DP subtree-bound induction, the sorting of patterns of total
absolute difference at most five, the direct enumeration of the six cost-six classes, or
`scripts/probes/probe_mca_pole_limit.py`. The three large mask-weight integers in
`mca_pole_limit_quoted_bounds` are quoted literals from the research note.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaPoleLimit

/-! ### 1. Pattern-count cap for gain 21 -/

theorem gain_pattern_cap :
    (∀ k m : ℕ, 0 < k → k * m ≤ 2 ^ k → m ≤ 2 ^ k / k) ∧
    2 ^ 21 / 21 = 99864 ∧
    21 * 99864 ≤ 2 ^ 21 ∧
    2 ^ 21 < 21 * 99865 := by
  refine ⟨fun k m hk hkm => ?_, by norm_num, by norm_num, by norm_num⟩
  exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hkm)

/-! ### 2. Quoted mask-weight comparisons -/

theorem mca_pole_limit_quoted_bounds :
    84725112030084137860166271165155287784580 < 256 * 2 ^ 128 ∧
    371426813833847172186566399503011840 < 602279437541889320413763297373968384 := by
  norm_num

/-! ### 3. Cost-six split triples -/

private def sixSplits : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 6), (0, 2, 4), (0, 3, 3), (1, 0, 5), (1, 1, 4), (1, 2, 3)]

theorem cost_six_splits :
    sixSplits.length = 6 ∧
    sixSplits.Nodup ∧
    sixSplits.all (fun t => t.1 + t.2.1 + t.2.2 == 6 && t.2.1 ≤ t.2.2) = true := by
  decide

end ArkLib.Research.ProximityGap.Frontier.McaPoleLimit
