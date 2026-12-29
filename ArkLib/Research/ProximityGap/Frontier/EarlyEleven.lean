/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Early Eleven

Exact half-rate weight-11 parameters, population ceilings, and Newton-length
bounds from `docs/research/proximity-gap/early-eleven.md`.

Main results:
- `ee_params`: exact constants `n = 2^30`, `D = 2^29 - 1`, `A = 722349000`,
  `gamma = A - D + 4 = 185478093`, and `722349000 < 722350000`.
- `ee_population_ceilings`: all four upper bounds for `d = 22..25` are strictly
  increasing and strictly below the residual requirement `R`.
- `ee_shortest_length`: for a shortest weight-11 monomial of length `r` with
  `3 <= r <= 11` and `11 <= 3 * r + q`, `r = 3` already satisfies `11 <= 3*r + q`
  when `q >= 2` and `r = 4` satisfies it for `q = 1`.
- `ee_grade_window`: from `d0 <= r + s <= d`, `3 * d <= max (3 * d) (3 * (r + s) + 2 * r)`
  and `max (3 * d) (3 * (r + s) + 2 * r) <= 3 * d + 22` whenever `r <= 11`.
- `ee_constant_step`: the four reported bounds increase by a constant step
  `52580585839563223016077992614952962` per degree.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the early weight-11 exclusion. -/
theorem ee_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722349000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185478093 ∧ A < 722350000 := by
  norm_num

/-- All four reported bounds (`d = 22..25`) sit strictly below the residual requirement `R`. -/
theorem ee_population_ceilings :
    let R : ℕ := 146759943553630590310599705471681762236
    let b22 : ℕ := 1115933921564352786027242097853071404
    let b23 : ℕ := 1168514507403916009043320090468024366
    let b24 : ℕ := 1221095093243479232059398083082977328
    let b25 : ℕ := 1273675679083042455075476075697930290
    0 < b22 ∧ b22 < b23 ∧ b23 < b24 ∧ b24 < b25 ∧ b25 < R := by
  norm_num

/-- Length inequality `11 <= 3 * r + q` holds at `r >= 3` for `q >= 2` and `r >= 4` for `q = 1`. -/
theorem ee_shortest_length (r q : ℕ)
    (h : (2 ≤ q ∧ 3 ≤ r) ∨ (q = 1 ∧ 4 ≤ r)) :
    11 ≤ 3 * r + q := by
  omega

/-- Grade window bounds `3 * d <= max (3 * d) (3 * (r + s) + 2 * r) <= 3 * d + 22`. -/
theorem ee_grade_window (d r s : ℕ) (hrs : r + s ≤ d) (hr : r ≤ 11) :
    3 * d ≤ max (3 * d) (3 * (r + s) + 2 * r) ∧
      max (3 * d) (3 * (r + s) + 2 * r) ≤ 3 * d + 22 := by
  omega

/-- Constant increment between consecutive degree rows (`d = 22, 23, 24, 25`). -/
theorem ee_constant_step :
    let step : ℕ := 52580585839563223016077992614952962
    1115933921564352786027242097853071404 + step = 1168514507403916009043320090468024366 ∧
    1168514507403916009043320090468024366 + step = 1221095093243479232059398083082977328 ∧
    1221095093243479232059398083082977328 + step = 1273675679083042455075476075697930290 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
