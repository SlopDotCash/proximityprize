/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Terminal Second-Prime Reduction Arithmetic

Formalizes the exact integer counts for reducing the last second-prime
predecessor (`n = 2^30`, `d = 67108863`, `t = 357913943`, `e = 715827881`) to
the low-polar cubic, both at `2*n + 1` and on the uniform interval
`671088640 ≤ e ≤ 715827881`.

Main results:
- `term_red_subquadratic_cap`: `34 + (e + 1) + 3 * 185 + 4 * 4128 < 2 * n`.
- `term_red_cubic_population`: `2 * n + 1 - 34 - (e + 1) = n + t - 34 = 1431655733`.
- `term_red_weight_gap`: exact kernel-minus-quotient gap `33554337 > 0` and
  Bézout checks `34 * 2^25 < 1431655733`, `34 * 2^25 < 1342177249`.
- `term_red_polar_cutoff`: at `W = 290805098` and `C = 1073564022`,
  `(5 * C - 2 * n - 23 * W + 54 * d) / 8 = 19462226` and `1410000062 < 1431655733`.
- `term_red_uniform_interval`: exact uniform-interval population and resultant
  degree checks for `e = 671088640`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Total capacity of all non-cubic factors is strictly below `2 * n`. -/
theorem term_red_subquadratic_cap :
    let n : ℕ := 2 ^ 30
    let e : ℕ := 715827881
    34 + (e + 1) + 3 * 185 + 4 * 4128 < 2 * n := by
  norm_num

/-- Minimum selected-label population carried by the remaining irreducible
cubic factor. -/
theorem term_red_cubic_population :
    let n : ℕ := 2 ^ 30
    let t : ℕ := 357913943
    let e : ℕ := 715827881
    2 * n + 1 - 34 - (e + 1) = n + t - 34 ∧
    n + t - 34 = 1431655733 := by
  norm_num

/-- Exact weight-exclusion capacity gap and plane Bézout applicability checks
at `h = 2^25`. -/
theorem term_red_weight_gap :
    2251799041933257 - 2251799008378920 = 33554337 ∧
    34 * 2 ^ 25 < 1431655733 ∧
    34 * 2 ^ 25 < 1342177249 := by
  norm_num

/-- Exact high-polar cutoff `3 * J - G(W) = 19462226` at `W = 290805098` and
resultant-degree check `1410000062 < 1431655733`. -/
theorem term_red_polar_cutoff :
    let n : ℤ := 2 ^ 30
    let d : ℤ := 67108863
    let W : ℤ := 290805098
    let C : ℤ := 1073564022
    (5 * C - 2 * n - 23 * W + 54 * d) / 8 = 19462226 ∧
    1410000062 < 1431655733 := by
  norm_num

/-- Uniform-interval cap checks at the lower endpoint `e = 671088640`. -/
theorem term_red_uniform_interval :
    let e0 : ℕ := 671088640
    2 * (e0 + 1) + 4 * 4128 + 34 < 3 * (e0 + 1) + 1 ∧
    1320000062 < 1342177249 ∧
    0 < 387914437758 ∧
    0 < 694658064894 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
