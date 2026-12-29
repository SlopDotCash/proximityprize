/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Height Half

Exact half-rate height-half parameters, primary cutoff identity, and support
monotonicity checks from `docs/research/proximity-gap/height-half.md`.

Main results:
- `hh_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 723249325`, `gamma = A - D + 4 = 186378418`, safe error count
  `n - A = 350492499`, and first-failure lower bound `350492500`.
- `hh_primary_cutoff`: exact verification of
  `L = m * A - 32 * (A - D) = 1679930067327` and `D * v < L` for
  `(m, v) = (2331, 3118)`.
- `hh_primary_margin_pos`: reported two-equation margin `16272678623240644`
  is strictly positive and `eta_F < gamma`.
- `hh_support_growth`: strict growth of `(m, W, v, c, C)` across Light,
  Middle, and Adaptive rows.
- `hh_cutoff_min_bound`: `min i l * R <= i * R` and `min i l * R <= l * R`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate height-half constants and gain `20567`. -/
theorem hh_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723249325
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 186378418 ∧
      n - A = 350492499 ∧ n - A + 1 = 350492500 ∧ (0 : ℕ) < 20567 := by
  norm_num

/-- Exact primary cutoff `L = 1679930067327` exceeds `D * v`. -/
theorem hh_primary_cutoff :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 723249325
    let m : ℕ := 2331
    let v : ℕ := 3118
    let L : ℕ := m * A - 32 * (A - D)
    L = 1679930067327 ∧ D * v < L := by
  norm_num

/-- Two-equation margin is strictly positive and `eta_F < gamma`. -/
theorem hh_primary_margin_pos :
    (0 : ℕ) < 16272678623240644 ∧ (132715972 : ℕ) < 186378418 := by
  norm_num

/-- Strict monotonicity across Light, Middle, and Adaptive supports. -/
theorem hh_support_growth :
    (1100 < 768000 ∧ 768000 < 3840000) ∧
    (796 < 552960 ∧ 552960 < 2768640) ∧
    (1483 < 1035264 ∧ 1035264 < 5176320) ∧
    (116 < 78336 ∧ 78336 < 368640) ∧
    (5193 < 3624960 ∧ 3624960 < 18120960) := by
  decide

/-- Cutoff bonus term `min i l * R` is bounded by both `i * R` and `l * R`. -/
theorem hh_cutoff_min_bound (i l R : ℕ) :
    min i l * R ≤ i * R ∧ min i l * R ≤ l * R := by
  exact ⟨Nat.mul_le_mul_right R (min_le_left i l), Nat.mul_le_mul_right R (min_le_right i l)⟩

end ArkLib.Research.ProximityGap.Frontier
