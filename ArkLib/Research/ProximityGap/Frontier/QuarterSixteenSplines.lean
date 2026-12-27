/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Four cubic heads on the sixteen-site quarter-rate domain (`quarter-sixteen-splines.md`)

Standalone Mathlib-only formalization of the signed-minor assignment histograms, the small-parameter
four-head inequalities, the cyclotomic norm transfer bounds (`2 ^ 144`, `2 ^ 736`, `432000 ^ 8`),
and the degree/orbit counts from `docs/research/proximity-gap/quarter-sixteen-splines.md`:

1. **`quarter_sixteen_counts`:** verifies:
   - `1792 * 24 = 43008` and `38400 + 256 + 768 + 1536 + 512 + 1536 = 43008`,
   - `1344 * 24 = 32256` and `29184 + 2048 + 1024 = 32256`,
   - `1 + 8 / 2 < 8 - 2` and `3 < 3 * 3 - 1`.
2. **`quarter_sixteen_norm_transfers`:** verifies:
   - `(8 ^ 6) ^ 8 = 2 ^ 144`,
   - `4 ^ (23 * 16) = 2 ^ 736`,
   - `4 ^ 24 < 2 ^ 64 - 2 ^ 32 + 1`,
   - `2 ^ 144 < 432000 ^ 8`.
3. **`quarter_sixteen_gluing_cap`:** verifies `4 * 7 = 28`, `28 + 4 = 32`, `12 + 2 = 14`,
   `22 + 2 = 24`, `16 ≤ 125`, and `125 ≤ 142`.
4. **`quarter_sixteen_lift_obstruction`:** for `d : ℕ` with `d ≤ 2`, proves `d < 4` (so a nonzero
   determinant of degree at most `2` cannot vanish at `4` distinct points), and verifies
   `4 * (32 / 4) = 32` and `512 = 16 * 32`.

This file does NOT formalize the signed-minor sieve, the cyclic/Klein-four/affine symmetry
searches, or `scripts/probes/probe_quarter_sixteen_splines.py` /
`probe_quarter_32_affine_symmetries.cpp`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterSixteenSplines

/-! ### 1. Exact assignment histogram sums and four-head inequalities -/

theorem quarter_sixteen_counts :
    (1792 * 24 = 43008 ∧ 38400 + 256 + 768 + 1536 + 512 + 1536 = 43008) ∧
    (1344 * 24 = 32256 ∧ 29184 + 2048 + 1024 = 32256) ∧
    1 + 8 / 2 < 8 - 2 ∧
    3 < 3 * 3 - 1 := by
  norm_num

/-! ### 2. Cyclotomic norm transfer bounds -/

theorem quarter_sixteen_norm_transfers :
    (8 ^ 6) ^ 8 = 2 ^ 144 ∧
    4 ^ (23 * 16) = 2 ^ 736 ∧
    4 ^ 24 < 2 ^ 64 - 2 ^ 32 + 1 ∧
    2 ^ 144 < 432000 ^ 8 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

/-! ### 3. 32-site incidence, rank, and orbit reduction counts -/

theorem quarter_sixteen_gluing_cap :
    4 * 7 = 28 ∧ 28 + 4 = 32 ∧ 12 + 2 = 14 ∧ 22 + 2 = 24 ∧ 16 ≤ 125 ∧ 125 ≤ 142 := by
  norm_num

/-! ### 4. Degree-2 determinant root exclusion and group orders -/

theorem quarter_sixteen_lift_obstruction (d : ℕ) (hd : d ≤ 2) :
    d < 4 ∧ 4 * (32 / 4) = 32 ∧ 512 = 16 * 32 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.QuarterSixteenSplines
