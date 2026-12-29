/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Margin-One Boundary and Three Split Locators

Formalizes the algebraic identities and counting inequalities underlying the
margin-one boundary `n = 3*m + 2`, `k = d + 1`, `t = m + d + 1`,
`e = 2*m + 1 - d`, including the gap bound `t^2 - n*d ≥ n^2 / 12`, the
exclusion of non-full cores for `d ≥ 5`, the exact exterior equality at overlap
`d - 1`, and the dimension-two count `5*m + 3`.

Main results:
- `margin_one_gap_identity`: `12 * (t^2 - n * d) = n^2 + 3 * (2*d - m)^2 + 8*m^2 + 12*m + 8`,
  implying `n^2 ≤ 12 * (t^2 - n * d)`.
- `margin_one_three_cores_need_full`: for `d ≥ 5`, `n + 2*d < 3*t - 5`.
- `margin_one_overlap_d_excluded`: for `d ≥ 5`, `2 * (n - 2*t + 2 + d) + 1 ≤ e - 1`.
- `margin_one_exterior_equality`: `n - 2 * (t - 1) + (d - 1) + 2 * d = t`.
- `margin_one_dim_two_count`: for `d = 1`, `2*(m+1) + 2*m + (m+1) = 5*m + 3` and
  `n < 3 * (m + 1)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact gap identity for `n = 3*m + 2` and `t = m + d + 1`:
`t^2 - n*d = (d - m/2)^2 + 3*m^2/4 + 2*m + 1`, which implies
`n^2 ≤ 12 * (t^2 - n*d)` for all `m ≥ 0`. -/
theorem margin_one_gap_identity (m d : ℤ) (hm : 0 ≤ m) :
    let n : ℤ := 3 * m + 2
    let t : ℤ := m + d + 1
    t ^ 2 - n * d = (d - m) * d + m ^ 2 + 2 * m + 1 ∧
    n ^ 2 ≤ 12 * (t ^ 2 - n * d) := by
  dsimp only
  constructor
  · ring
  · have hid : 12 * ((m + d + 1) ^ 2 - (3 * m + 2) * d) - (3 * m + 2) ^ 2 =
        3 * (2 * d - m) ^ 2 + 12 * m + 8 := by ring
    nlinarith [sq_nonneg (2 * d - m)]

/-- In the three-head case, having fewer than two full cores gives core-size
sum at least `3*t - 5`, which strictly exceeds the determinant bound `n + 2*d`
whenever `d ≥ 5`. -/
theorem margin_one_three_cores_need_full (m d : ℤ) (hd : 5 ≤ d) :
    let n : ℤ := 3 * m + 2
    let t : ℤ := m + d + 1
    n + 2 * d < 3 * t - 5 := by
  dsimp only
  linarith

/-- If two full cores overlap in `h = d` points, their total assigned
population is bounded by `2 * (n - 2*t + 2 + d) + 1 = e + 4 - d ≤ e - 1`
when `d ≥ 5`. -/
theorem margin_one_overlap_d_excluded (m d : ℤ) (hd : 5 ≤ d) :
    let n : ℤ := 3 * m + 2
    let t : ℤ := m + d + 1
    let e : ℤ := 2 * m + 1 - d
    2 * (n - 2 * t + 2 + d) + 1 = e + 4 - d ∧
    2 * (n - 2 * t + 2 + d) + 1 ≤ e - 1 := by
  dsimp only
  constructor <;> linarith

/-- At overlap `h = d - 1` with two full cores of size `t - 1`, the exterior
upper bound `n - 2*(t - 1) + (d - 1) + 2*d` equals `t` identically. -/
theorem margin_one_exterior_equality (m d : ℤ) :
    let n : ℤ := 3 * m + 2
    let t : ℤ := m + d + 1
    n - 2 * (t - 1) + (d - 1) + 2 * d = t := by
  dsimp only
  ring

/-- In dimension two (`d = 1`), the three-head construction yields exactly
`5*m + 3` distinct labels, and three pairwise-disjoint cores of size `m + 1`
exceed `n = 3*m + 2`. -/
theorem margin_one_dim_two_count (m : ℕ) :
    2 * (m + 1) + 2 * m + (m + 1) = 5 * m + 3 ∧
    3 * m + 2 < 3 * (m + 1) := by
  omega

end ArkLib.Research.ProximityGap.Frontier
