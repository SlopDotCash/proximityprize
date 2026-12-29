/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Critical Product

Exact half-rate primary-support parameters, critical-product degree bounds,
and grading-additivity inequalities from
`docs/research/proximity-gap/critical-product.md`.

Main results:
- `cp_params`: exact half-rate constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 722000000`, and primary support caps `(v, W, c, C) = (3317, 1843, 401, 11681)`.
- `cp_product_caps`: reported critical-product bounds `deg_Y G <= 64`, `w(G) <= 20`,
  `deg_{Y4} G <= 5`, and `Delta_*(G) <= 35486562831` sit strictly below the primary caps.
- `cp_excess_pos`: the contact excess lower bound `34722859` is strictly positive
  and below `A - D = 185129089`.
- `cp_grade_cap`: for any monomial with total degree `u` and positive-slot degree
  `x <= u`, `3 * u + 2 * x <= 5 * u`.
- `cp_height_additivity`: if `deg_X + D * u - w <= Delta` with `w <= D * u`, then
  `deg_X + D * u = Delta_eff + w` for `Delta_eff = deg_X + D * u - w`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants and primary support caps. -/
theorem cp_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722000000
    n = 2 * k ∧ D = 536870911 ∧ D < A ∧ A < n ∧
      (3317 : ℕ) > 1843 ∧ 1843 > 401 ∧ 3 * 3317 < 11681 := by
  norm_num

/-- Critical-product caps sit strictly below the primary support caps. -/
theorem cp_product_caps :
    64 < 3317 ∧ 20 < 1843 ∧ 5 < 401 ∧
    (35486562831 : ℕ) < 67 * (2 ^ 29 - 1) := by
  norm_num

/-- Contact excess lower bound `34722859` is positive and below `A - D`. -/
theorem cp_excess_pos :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    0 < 34722859 ∧ 34722859 < A - D := by
  norm_num

/-- Grade bound `3 * u + 2 * x <= 5 * u` when `x <= u`. -/
theorem cp_grade_cap (u x : ℕ) (hx : x ≤ u) :
    3 * u + 2 * x ≤ 5 * u := by
  omega

/-- Discounted-degree rearrangement when `w <= D * u`. -/
theorem cp_height_additivity (degX D u w : ℕ) (hw : w ≤ D * u) :
    (degX + D * u - w) + w = degX + D * u := by
  omega

end ArkLib.Research.ProximityGap.Frontier
