/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Rational centers with several poles on the quotient grid (`projective-locator-information.md`)

Standalone Mathlib-only formalization of the information-set multiplicity bound, the exact class
counts across orders `64` and `128`, the `m = b + r - 1` parameter rows, and the budget
inequalities against `2 ^ 30` and `2 ^ 29` from
`docs/research/proximity-gap/projective-locator-information.md`:

1. **`complement_info_weight_symm`:** for `s c m u W L : ℕ`, proves
   `s * W ≤ c * m * L → s * W ≤ c * (u - m) * L → s * W ≤ c * min m (u - m) * L`.
2. **`affine_class_count_sums`:** checks that the reported load ratios satisfy `5 * c ≤ 2 * s`
   for `(s, c) ∈ {(3, 1), (5, 2), (8, 3), (10, 4)}`, and checks the exact class sums:
   - order `64` triples: `30 + 5 = 35`,
   - order `128` triples: `62 + 6 = 68`,
   - order `128` quartets: `1162 + 420 + 2 + 10 = 1594`,
   - order `128` residual quintets: `3323 + 712 + 42 + 8 = 4085`.
3. **`projective_locator_table_checks`:** verifies all five table rows (`m = b + r - 1` and
   strictly below `2 ^ 29 < 2 ^ 30`):
   - `(64, 32, 3, 34, 421645935)`,
   - `(64, 16, 3, 18, 25947093)`,
   - `(128, 16, 4, 19, 192764400)`,
   - `(128, 8, 3, 10, 7108458)`,
   - `(128, 8, 4, 11, 328065)`.
4. **`mod257_ternary_distinct`:** verifies that `-1, 0, 1 : ZMod 257` are pairwise distinct (so
   reducing the integer displacement matrix modulo `257` preserves uniqueness of bits on an
   information set `I`).

This file does NOT formalize the order-`64` / order-`128` unit-lattice/ellipsoid transfers, the
rank certificates of `scripts/probes/probe_projective_locator_information.py` or
`scripts/probes/probe_projective_locator_quintets.py`, or the exact binary search certifying each
table maximum.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ProjectiveLocatorInformation

/-! ### 1. Complement symmetry of the multi-information-set weight bound -/

theorem complement_info_weight_symm (s c m u W L : ℕ)
    (h1 : s * W ≤ c * m * L) (h2 : s * W ≤ c * (u - m) * L) :
    s * W ≤ c * min m (u - m) * L := by
  by_cases hm : m ≤ u - m
  · simpa [min_eq_left hm] using h1
  · simpa [min_eq_right (le_of_not_ge hm)] using h2

/-! ### 2. Reported affine orbit class sums -/

theorem affine_class_count_sums :
    30 + 5 = 35 ∧
    62 + 6 = 68 ∧
    1162 + 420 + 2 + 10 = 1594 ∧
    3323 + 712 + 42 + 8 = 4085 ∧
    5 * 1 ≤ 2 * 3 ∧
    5 * 2 ≤ 2 * 5 ∧
    5 * 3 ≤ 2 * 8 ∧
    5 * 4 ≤ 2 * 10 := by
  norm_num

/-! ### 3. Table degree identities and budget checks against `2^29 < 2^30` -/

theorem projective_locator_table_checks :
    (32 + 3 - 1 = 34 ∧ 421645935 < 2 ^ 29) ∧
    (16 + 3 - 1 = 18 ∧ 25947093 < 2 ^ 29) ∧
    (16 + 4 - 1 = 19 ∧ 192764400 < 2 ^ 29) ∧
    (8 + 3 - 1 = 10 ∧ 7108458 < 2 ^ 29) ∧
    (8 + 4 - 1 = 11 ∧ 328065 < 2 ^ 29) ∧
    2 ^ 22 < 2 ^ 29 ∧
    2 ^ 29 < 2 ^ 30 := by
  norm_num

/-! ### 4. Pairwise distinctness of `{-1, 0, 1}` modulo `257` -/

theorem mod257_ternary_distinct :
    ((-1 : ZMod 257) ≠ 0) ∧ ((1 : ZMod 257) ≠ 0) ∧ ((-1 : ZMod 257) ≠ 1) := by
  decide

end ArkLib.Research.ProximityGap.Frontier.ProjectiveLocatorInformation
