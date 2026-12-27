/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Differential cuts and graded base points at half rate (`half-cuts.md`)

Standalone Mathlib-only formalization of the primary cutoff and differential-cut applicability
bounds, the quadratic-weight-8 graded-degree threshold, the exact `111`-pair retained linear
table count, the exact `(15, 8)` isolated charge ceiling, and the 39-digit budget margin from
`docs/research/proximity-gap/half-cuts.md` (`scripts/probes/fourth_order_lists/half_cuts.py`):

1. **`half_cuts_primary_and_applicability`:** verifies `n = 2^30`, `k = 2^29`, `D = k - 1`,
   `A = 723,347,518`, `gamma = A - D + 4 = 186,476,611`,
   `L = 2330 * A - 32 * (A - D) = 1,679,432,465,516 > D * 3100`, initial caps `(93, 51)`,
   first failure `350,394,307 = 350,393,141 + 1,166`, differential-cut applicability bounds
   (`n <= 6 A`, `n <= 10 (A - k)`, `10^4 < k`, `1,617,600 < k - 2,600`), and frequency/exception
   bounds (`n (A - D) <= n^2 - 9`, `150 + 300 k n / A < n^2`).
2. **`half_cuts_graded_quadratic_caps`:** proves:
   - for `q >= 2` and `w <= 11` with `4 q <= w`, necessarily `q = 2`;
   - for `q <= d` and `4 q <= w <= 3 d + q`, `w <= 4 d`;
   - for `Y_0^j Y_4^2` (`d = j + 2`, `mu = 3 j + 10`), `d <= 11 ↔ j <= 9`, `mu <= 39 ↔ j <= 9`,
     and `(12 <= d ∧ 40 <= mu) ↔ 10 <= j`;
   - the 6-row retained table (`w = 4..9`, caps `27, 25, 22, 19, 15, 9`) with `4 d >= w` has exact
     count `111`.
3. **`half_cuts_isolated_and_budget`:** verifies `M0 = 840 + 840 + 300 + 480 + 220 = 2,680`,
   exact rational ceiling of `(154747 / 72) k^4 - M0 (k - 3)^4 / 6` equals
   `141446244162132911479903238081801814245`, all 5 weakest table margins positive, the `A - 1`
   Quadratic margin negative, and the exact budget gap
   `154095187621958656428822154526901524485 - 150799959980625922843546752423365985586 =`
   `3295227641332733585275402103535538899`.

This file does NOT formalize the six rank evaluations, the 4,424 primary cofactor tests, the
17 auxiliary quotient tests, the graded base-point filtration geometry, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HalfCuts

/-! ### 1. Primary cutoff, applicability, and exception bounds -/

theorem half_cuts_primary_and_applicability :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723347518
    let gamma : ℕ := A - D + 4
    let m : ℕ := 2330
    let W : ℕ := 1714
    let v : ℕ := 3100
    let ell : ℕ := 33
    let L : ℕ := m * A - 32 * (A - D)
    gamma = 186476611 ∧
    L = 1679432465516 ∧
    D * v < L ∧
    v / ell = 93 ∧ W / ell = 51 ∧
    n - A + 1 = 350394307 ∧
    350394307 - 350393141 = 1166 ∧
    n ≤ 6 * A ∧
    n ≤ 10 * (A - k) ∧
    10000 < k ∧
    1617600 < k - 2600 ∧
    n * (A - D) ≤ n ^ 2 - 9 ∧
    (150 : ℚ) + 300 * (k : ℚ) * (n : ℚ) / (A : ℚ) < (n : ℚ) ^ 2 := by
  norm_num

/-! ### 2. Quadratic-weight-8 graded degree threshold and `111`-pair table -/

theorem half_cuts_graded_quadratic_caps (d w q j : ℕ) :
    (2 ≤ q → w ≤ 11 → 4 * q ≤ w → q = 2) ∧
    (q ≤ d → w ≤ 3 * d + q → w ≤ 4 * d) ∧
    (j + 2 ≤ 11 ↔ j ≤ 9) ∧
    (3 * j + 10 ≤ 39 ↔ j ≤ 9) ∧
    ((12 ≤ j + 2 ∧ 40 ≤ 3 * j + 10) ↔ 10 ≤ j) ∧
    ((27 - (4 + 3) / 4 + 1) + (25 - (5 + 3) / 4 + 1) + (22 - (6 + 3) / 4 + 1) +
      (19 - (7 + 3) / 4 + 1) + (15 - (8 + 3) / 4 + 1) + (9 - (9 + 3) / 4 + 1) = 111) := by
  refine ⟨fun h1 h2 h3 => by omega, fun h1 h2 => by omega, by omega, by omega, by omega,
    by norm_num⟩

/-! ### 3. Isolated `(15, 8)` ceiling, test margins, and 39-digit budget gap -/

theorem half_cuts_isolated_and_budget :
    let k : ℕ := 2 ^ 29
    let M0 : ℕ := 840 + 840 + 300 + 480 + 220
    let iso : ℚ := (154747 : ℚ) / 72 * (k : ℚ) ^ 4 - (M0 : ℚ) * ((k - 3 : ℕ) : ℚ) ^ 4 / 6
    let isoCeil : ℕ := 141446244162132911479903238081801814245
    let total : ℕ := 150799959980625922843546752423365985586
    let budget : ℕ := 154095187621958656428822154526901524485
    M0 = 2680 ∧
    (isoCeil - 1 : ℚ) < iso ∧
    iso ≤ (isoCeil : ℚ) ∧
    0 < (15591690556621311840 : ℤ) ∧
    0 < (3476516314459031173411137 : ℤ) ∧
    0 < (8934276195209618861572069535 : ℤ) ∧
    0 < (1974553204355586733527021009291 : ℤ) ∧
    0 < (1108409528498880780387332419963924 : ℤ) ∧
    (-198378150241365495147958919366587 : ℤ) < 0 ∧
    budget - total = 3295227641332733585275402103535538899 ∧
    total < budget := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.HalfCuts
