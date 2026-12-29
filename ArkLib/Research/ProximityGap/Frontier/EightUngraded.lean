/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eight Ungraded

Exact half-rate linear weight-8 parameters, contact-order caps, and signed-test
floor monotonicity from `docs/research/proximity-gap/eight-ungraded.md`.

Main results:
- `eu_params`: exact constants `n = 2^30`, `D = 2^29 - 1`, `A = 722500000`,
  and `gamma = A - D + 4 = 185629093`.
- `eu_common_support`: common support `(m, W, v, c) = (140000, 120492, 188109, 24727)`
  satisfies `c < W < m < v`.
- `eu_table_floors_increasing`: the eleven reported floors for `d = 23..33`
  are strictly increasing from `74367` to `1842965`.
- `eu_excess_slope_pos`: from `rho * z < Z'`, we have `0 < Z' - rho * z`.
- `eu_d22_threshold`: the degree-22 threshold `e >= 285294329` satisfies
  `0 < 285294329 < D`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the ungraded linear weight-8 cuts. -/
theorem eu_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722500000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185629093 ∧ D < A ∧ A < n := by
  norm_num

/-- Common support parameter ordering `c < W < m < v`. -/
theorem eu_common_support :
    24727 < 120492 ∧ 120492 < 140000 ∧ 140000 < 188109 := by
  decide

/-- All eleven reported floors for `d = 23..33` are strictly increasing. -/
theorem eu_table_floors_increasing :
    74367 < 242731 ∧ 242731 < 447224 ∧ 447224 < 638030 ∧
    638030 < 836773 ∧ 836773 < 985885 ∧ 985885 < 1181224 ∧
    1181224 < 1366111 ∧ 1366111 < 1509169 ∧ 1509169 < 1612615 ∧
    1612615 < 1842965 := by
  decide

/-- Strict positivity of the excess slope `Z' - rho * z`. -/
theorem eu_excess_slope_pos (Z' rho z : ℕ) (h : rho * z < Z') :
    0 < Z' - rho * z := by
  omega

/-- Degree-22 signed-test threshold lies strictly between `0` and `D = 2^29 - 1`. -/
theorem eu_d22_threshold :
    (0 : ℕ) < 285294329 ∧ (285294329 : ℕ) < 2 ^ 29 - 1 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
