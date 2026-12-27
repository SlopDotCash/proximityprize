/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Three-head scores from cross ratios of monomials on the first-prime subgroup
(`quarter-monomial-cross-ratio.md`)

Standalone Mathlib-only formalization of the score/degree inequalities, the parity-gap union
bound forcing a nonzero gap divisible by `N / 2`, the four-point matching bound for `(1)`, and
the exact `n = 2 ^ 30` threshold arithmetic from
`docs/research/proximity-gap/quarter-monomial-cross-ratio.md`:

1. **`cross_ratio_score_forces_large`:** for `N m r : ℕ` with `r ≤ 3 * m`, if
   `9 * N < 16 * (2 * r - 3 * m)` (over `ℤ`), proves `3 * N < 16 * m` and `9 * N < 16 * r`.
2. **`parity_gap_forces_half_period`:** for `N : ℕ` with `64 ≤ N`, proves
   `N / 2 + 4 ≤ 9 * N / 16` (so if mixed-parity pairs give `≤ 4` coincidences and same-parity
   pairs give `≤ N / 2`, the total cannot exceed `9 * N / 16`).
3. **`four_order_matching_bound`:** for any `w w' : ℕ` (representing the minimum pairwise
   vanishing order `w` and the closest internal order `w'` in a size-3 group at a four-way root),
   proves:
   - `2 * w ≤ 4 * w` (size-≤2 groups),
   - `w' + w ≤ w' + 3 * w` (size-3 group).
4. **`first_prime_three_head_threshold`:** verifies at `n = 2 ^ 30`:
   - `9 * n / 16 = 603979776`,
   - `n - 480946859 = 592794965`,
   - `2 * 592794965 - 3 * (n / 4 - 2) = 380283568` and `380283568 ≤ 603979776`.

This file does NOT formalize the Laurent monomial cross-ratio reduction, the `N ≤ 32` three-head
bound (`quarter-three-heads-32-fibers.md`), or the binomial gcd multiplicity proof of `(1)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterMonomialCrossRatio

/-! ### 1. Improved score forces `m > 3N / 16` and `r > 9N / 16` -/

theorem cross_ratio_score_forces_large (N m r : ℕ)
    (hr : r ≤ 3 * m) (himp : 9 * (N : ℤ) < 16 * (2 * (r : ℤ) - 3 * (m : ℤ))) :
    3 * N < 16 * m ∧ 9 * N < 16 * r := by
  omega

/-! ### 2. Union bound forcing a gap divisible by `N / 2` -/

theorem parity_gap_forces_half_period (N : ℕ) (hN : 64 ≤ N) :
    N / 2 + 4 ≤ 9 * N / 16 := by
  omega

/-! ### 3. Matching inequalities at a four-way root -/

theorem four_order_matching_bound (w w' : ℕ) :
    2 * w ≤ 4 * w ∧ w' + w ≤ w' + 3 * w := by
  omega

/-! ### 4. First-prime quarter-rate threshold arithmetic at `n = 2^30` -/

theorem first_prime_three_head_threshold :
    let n : ℕ := 2 ^ 30
    let e : ℕ := 480946859
    let m : ℕ := n / 4 - 2
    9 * n / 16 = 603979776 ∧
    n - e = 592794965 ∧
    2 * (n - e) - 3 * m = 380283568 ∧
    380283568 ≤ 9 * n / 16 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterMonomialCrossRatio
