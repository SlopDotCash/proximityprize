/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Layers Half

Exact half-rate leading cubic coefficient parameters, population ceilings, and
threshold checks from `docs/research/proximity-gap/cubic-layers-half.md`.

Main results:
- `clh_params`: exact half-rate constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  and `A = 722000000`.
- `clh_population_ceilings`: both population ceilings (`M = 0..16` and `M = 17`)
  are strictly positive and strictly below `145 * 10^36`.
- `clh_overflow_threshold`: the required overflow population
  `147694353600717059128559669994002043836` strictly exceeds `145 * 10^36`.
- `clh_moment_thresholds`: exact comparison `4591 / 10000 < 23 / 50`
  (written in integer cross-multiplied form `4591 * 50 < 23 * 10000`).
- `clh_degree_forcing`: `Y0^17 * Y4^3` forces total jet degree at least `20`,
  and `e = 139525071 < 145613431 < A - D`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the leading cubic coefficient bound. -/
theorem clh_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722000000
    n = 2 * k ∧ D = 536870911 ∧ D < A ∧ A < n := by
  norm_num

/-- Both reported population ceilings sit strictly below `145 * 10^36`. -/
theorem clh_population_ceilings :
    let cap : ℕ := 145 * 10 ^ 36
    (0 : ℕ) < 6037857170339841045896002765455360 ∧
    (6037857170339841045896002765455360 : ℕ) < 11104848805207532841610639435969878 ∧
    (11104848805207532841610639435969878 : ℕ) < cap := by
  norm_num

/-- The overflow-branch requirement strictly exceeds `145 * 10^36`. -/
theorem clh_overflow_threshold :
    145 * 10 ^ 36 < (147694353600717059128559669994002043836 : ℕ) := by
  norm_num

/-- Cross-multiplied comparison `4591 / 10000 < 23 / 50`. -/
theorem clh_moment_thresholds :
    4591 * 50 < 23 * 10000 := by
  decide

/-- Degree forcing `17 + 3 = 20` and excess threshold ordering `e16 < e17 < A - D`. -/
theorem clh_degree_forcing :
    17 + 3 = 20 ∧ 139525071 < 145613431 ∧ 145613431 < 722000000 - (2 ^ 29 - 1) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
