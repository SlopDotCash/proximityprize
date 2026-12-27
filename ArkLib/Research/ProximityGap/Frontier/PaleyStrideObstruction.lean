/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Short-power stride obstruction (`paley-stride-obstruction.md`)

Standalone Mathlib-only formalization of the exponent accounting inequalities, the quadratic
pair-hit bound `(l / H) ^ 2 ≤ 2 * l * (l - 1) / H ^ 2` for `l ≥ 2`, the 24-plant union-bound
exponent identities, and the small-prime control checks (`1019`, `5003`) from
`docs/research/proximity-gap/paley-stride-obstruction.md`:

1. **`stride_obstruction_exponent_loss`:** for `M N H : ℕ` with `M * N ≤ H`, proves
   `M * N ^ 3 ≤ H * N ^ 2`, and for `β : ℝ`, proves `3 * (1 / 4 : ℝ) = 3 / 4 ∧ (3 / 4 : ℝ) < 1`
   and `4 * β + 2 * (1 / 4 - β / 2) - 1 = -1 / 2 + 3 * β`.
2. **`stride_obstruction_forced_cost`:** for `r : ℕ` with `3 ≤ r`, proves
   `1 - (2 * r : ℤ) ≤ -5`, and for `l H : ℝ` with `0 < H` and `2 ≤ l`, proves
   `(l / H) ^ 2 ≤ 2 * l * (l - 1) / H ^ 2`.
3. **`stride_obstruction_union_exp`:** verifies `24 * (1 / 4 : ℚ) = 6`, `5 - 6 = -1`,
   `(1 / 4 : ℚ) + 1 / 4 + 1 / 2 = 1`, and `2 ^ (2 * 3 - 1) = 32`.
4. **`stride_obstruction_table_primes`:** verifies `Nat.Prime 1019`, `Nat.Prime 5003`,
   `2 < 1019`, and `2 < 5003`.

This file does NOT formalize the random planted kernel construction, Hoeffding concentration on
unforced signs, the 24-plant query-line union bound, or
`scripts/probes/probe_paley_stride_obstruction.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyStrideObstruction

/-! ### 1. Short-stride exponent comparisons -/

theorem stride_obstruction_exponent_loss (M N H : ℕ) (h : M * N ≤ H) (β : ℝ) :
    M * N ^ 3 ≤ H * N ^ 2 ∧
    (3 * (1 / 4 : ℝ) = 3 / 4 ∧ (3 / 4 : ℝ) < 1) ∧
    4 * β + 2 * (1 / 4 - β / 2) - 1 = -1 / 2 + 3 * β := by
  exact ⟨by nlinarith, by norm_num, by ring⟩

/-! ### 2. Forced-hit exponent and pair bound for `l ≥ 2` -/

theorem stride_obstruction_forced_cost (r : ℕ) (hr : 3 ≤ r) (l H : ℝ)
    (hH : 0 < H) (hl : 2 ≤ l) :
    1 - (2 * r : ℤ) ≤ -5 ∧ (l / H) ^ 2 ≤ 2 * l * (l - 1) / H ^ 2 := by
  refine ⟨by omega, ?_⟩
  have hH2 : 0 < H ^ 2 := pow_pos hH 2
  rw [div_pow, div_le_div_iff₀ hH2 hH2]
  exact mul_le_mul_of_nonneg_right (by nlinarith : l ^ 2 ≤ 2 * l * (l - 1)) hH2.le

/-! ### 3. Union-bound exponent arithmetic -/

theorem stride_obstruction_union_exp :
    24 * (1 / 4 : ℚ) = 6 ∧
    (5 : ℤ) - 6 = -1 ∧
    (1 / 4 : ℚ) + 1 / 4 + 1 / 2 = 1 ∧
    2 ^ (2 * 3 - 1) = 32 := by
  norm_num

/-! ### 4. Finite control primes `1019` and `5003` -/

theorem stride_obstruction_table_primes :
    Nat.Prime 1019 ∧ Nat.Prime 5003 ∧ 2 < 1019 ∧ 2 < 5003 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyStrideObstruction
