-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-pair-products.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListPairProducts

/-!
# Quadratically Many Conjugate-Anchor Pair Products

Standalone verification of the four-rate agreement counts, constant-translate
caps, and expansion-bit tables from `list-pair-products.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Exact agreement-plus-error splits across all four rates. -/
theorem lpp_error_splits :
    549453857 + 524287967 = nLen ∧
    278921215 + 794820609 = nLen ∧
    142606335 + 931135489 = nLen ∧
    71303167 + 1002438657 = nLen := by
  norm_num [nLen]

/-- Constant-translate upper bounds `⌊n / A⌋` at the four rates. -/
theorem lpp_const_translate_caps :
    nLen / 549453857 = 1 ∧
    nLen / 278921215 = 3 ∧
    nLen / 142606335 = 7 ∧
    nLen / 71303167 = 15 := by
  norm_num [nLen]

/-- Density lower bounds decrease strictly as rate decreases (`1/2 -> 1/16`). -/
theorem lpp_density_strict_dec :
    (15249 : ℕ) > 5240 ∧
    (5240 : ℕ) * 10 > 6049 ∧
    (6049 : ℕ) * 100 > 8100 := by
  norm_num

/-- Expansion bits decrease monotonically (`124 > 122 > 119 > 113`). -/
theorem lpp_expansion_bits_dec :
    (124 : ℕ) > 122 ∧ (122 : ℕ) > 119 ∧ (119 : ℕ) > 113 := by
  norm_num

/-- Disjointness of hit sets limits constant translates `c` to `c ≤ n / A`. -/
theorem lpp_disjoint_cap (c A n : ℕ) (hA : 0 < A) (h : c * A ≤ n) :
    c ≤ n / A :=
  (Nat.le_div_iff_mul_le hA).mpr h

end ArkLib.Research.ProximityGap.Frontier.ListPairProducts
