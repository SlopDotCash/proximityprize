/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Early Twelve

Exact half-rate weight-12 parameters, population ceilings, and separant-deficit
inequalities from `docs/research/proximity-gap/early-twelve.md`.

Main results:
- `etw_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 722200000`, `gamma = A - D + 4 = 185329093`, and `A < 722350000`.
- `etw_population_ceilings`: both population ceilings (`d = 22` and `d = 23`)
  are strictly positive and strictly below the residual requirement `R`.
- `etw_separant_deficit`: if `sum g_a <= Delta + gamma`, then the deficit
  `u = Delta + gamma - sum g_a` satisfies `u + sum g_a = Delta + gamma`.
- `etw_separant_deg_cap`: the evaluated separant degree bound `Delta - D + 4`
  satisfies `(Delta - D + 4) + A = Delta + gamma` when `D <= Delta`.
- `etw_degree_window`: for `d in {22, 23}` and `q in {1, 2}`, `4 * q <= 12 <= 4 * d`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the weight-12 exclusion. -/
theorem etw_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722200000
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 185329093 ∧ A < 722350000 := by
  norm_num

/-- Both population ceilings (`d = 22, 23`) sit strictly below the residual requirement `R`. -/
theorem etw_population_ceilings :
    let R : ℕ := 146759943553630590310599705471681762236
    let b22 : ℕ := 1423868705949765979887805798844552578
    let b23 : ℕ := 1491186140998611539619884933396343513
    0 < b22 ∧ b22 < b23 ∧ b23 < R := by
  norm_num

/-- Nonnegativity rearrangement of the separant deficit `u = Delta + gamma - sum g`. -/
theorem etw_separant_deficit (Delta gamma sumG : ℕ) (h : sumG ≤ Delta + gamma) :
    (Delta + gamma - sumG) + sumG = Delta + gamma := by
  omega

/-- Evaluated separant degree bound plus `A` equals `Delta + gamma`. -/
theorem etw_separant_deg_cap (Delta D A : ℕ) (hD : D ≤ Delta) (hAD : D ≤ A) :
    (Delta - D + 4) + A = Delta + (A - D + 4) := by
  omega

/-- Valid weight-12 degree and last-degree bounds for `d in {22, 23}` and `q in {1, 2}`. -/
theorem etw_degree_window (d q : ℕ) (hd : d = 22 ∨ d = 23) (hq : q = 1 ∨ q = 2) :
    4 * q ≤ 12 ∧ 12 ≤ 4 * d := by
  omega

end ArkLib.Research.ProximityGap.Frontier
