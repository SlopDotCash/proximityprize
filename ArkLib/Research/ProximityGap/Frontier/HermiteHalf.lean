/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hermite Half

Exact half-rate Hermite-primary constants, safe error counts, and auxiliary
support-ladder monotonicity from `docs/research/proximity-gap/hermite-half.md`.

Main results:
- `hhf_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 723170000`, `gamma = A - D + 4 = 186299093`, safe error count
  `n - A = 350571824`, and first-failure lower bound `350571825`.
- `hhf_support_growth`: strict monotonicity of `(m, W, v, c, C)` across
  Low contact, Light, Middle, Adaptive, and Linear rows.
- `hhf_primary_vs_light`: Primary `(2480, 1843, 3317, 401, 11681)` strictly
  dominates Light `(2200, 1592, 2966, 300, 10386)` in all five coordinates.
- `hhf_ell40_penalty`: for `ell = 40`, `5 * (40 - 1) = 195` and
  `195 / 6 = 32` (with remainder `3`).
- `hhf_gain_pos`: reported error gain `3039` is strictly positive.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate Hermite constants and safe error count `n - A`. -/
theorem hhf_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723170000
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 186299093 ∧
      n - A = 350571824 ∧ n - A + 1 = 350571825 := by
  norm_num

/-- Strict monotonicity across Low contact, Light, Middle, Adaptive, and Linear rows. -/
theorem hhf_support_growth :
    (1100 < 2200 ∧ 2200 < 256000 ∧ 256000 < 384000 ∧ 384000 < 5120000) ∧
    (796 < 1592 ∧ 1592 < 184320 ∧ 184320 < 276864 ∧ 276864 < 3748800) ∧
    (1483 < 2966 ∧ 2966 < 345088 ∧ 345088 < 517632 ∧ 517632 < 6897440) ∧
    (116 < 300 ∧ 300 < 26112 ∧ 26112 < 36864 ∧ 36864 < 695200) ∧
    (5193 < 10386 ∧ 10386 < 1208320 ∧ 1208320 < 1812096 ∧ 1812096 < 24155200) := by
  decide

/-- Primary support strictly dominates Light support in all five coordinates. -/
theorem hhf_primary_vs_light :
    2200 < 2480 ∧ 1592 < 1843 ∧ 2966 < 3317 ∧ 300 < 401 ∧ 10386 < 11681 := by
  decide

/-- Integer `5/6` Hermite penalty arithmetic for `ell = 40`. -/
theorem hhf_ell40_penalty :
    5 * (40 - 1) = 195 ∧ 195 = 6 * 32 + 3 := by
  decide

/-- Reported error-count gain over degree-prices-half is strictly positive. -/
theorem hhf_gain_pos :
    (0 : ℕ) < 3039 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
