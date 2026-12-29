/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Hit Moment

Exact quarter-rate cubic-coefficient parameters, population bounds, and local
order inequalities from `docs/research/proximity-gap/cubic-hit-moment.md`.

Main results:
- `chm_params`: exact constants `n = 2^30`, `k = 2^28`, `D = k - 1`,
  agreement interval `[474300000, 474345000]`, and `33000000 < D`.
- `chm_population_ordering`: in both rows (`U = 14000000` and `U = 30000000`),
  the regular population cap is strictly positive and strictly below the combined cap.
- `chm_variation_lower_bound`: for any `g >= 0`, `g - 2 - (if g >= 14 then 1 else 0)`
  equals `g - 3` when `g >= 14` and `g - 2` when `g < 14`.
- `chm_local_order_upper`: if `g <= nu2` and `g <= nu1 + 2 + (if 11 <= nu1 then 1 else 0)`,
  then `g <= nu1 + 3`.
- `chm_ordinate_degree_cap`: for `G` of total degree `23`, weight `11`, and last
  degree `2`, `deg_Y B <= 20` since `Y3 * Y4^2` uses `3` jet variables.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact quarter-rate constants for the cubic hit-moment bound. -/
theorem chm_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    n = 4 * k ∧ D = 268435455 ∧ D < 474300000 ∧
      474300000 < 474345000 ∧ 474345000 < n ∧ 33000000 < D := by
  norm_num

/-- In both table rows, the regular population cap sits strictly below the combined cap. -/
theorem chm_population_ordering :
    (0 : ℕ) < 472656452077039135582933776728084 ∧
    (472656452077039135582933776728084 : ℕ) < 472656461101033484923375698024599 ∧
    (472656461101033484923375698024599 : ℕ) < 9841461275540158211468872694366228 ∧
    (9841461275540158211468872694366228 : ℕ) < 9841461463434114909751661823791455 := by
  norm_num

/-- Piecewise evaluation of `g - 2 - 1_{g >= 14}`. -/
theorem chm_variation_lower_bound (g : ℕ) :
    (g - 2 - (if 14 ≤ g then 1 else 0)) = if 14 ≤ g then g - 3 else g - 2 := by
  split_ifs <;> omega

/-- Combined local order bound implies `g <= nu1 + 3`. -/
theorem chm_local_order_upper (g nu1 : ℕ)
    (h : g ≤ nu1 + 2 + (if 11 ≤ nu1 then 1 else 0)) :
    g ≤ nu1 + 3 := by
  split_ifs at h <;> omega

/-- Ordinate degree cap `m <= 20` for `B = [Y3 * Y4^2] G` when `deg G = 23`. -/
theorem chm_ordinate_degree_cap (m : ℕ) (h : m + 3 ≤ 23) :
    m ≤ 20 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
