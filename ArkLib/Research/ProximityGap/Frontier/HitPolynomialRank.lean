/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hit Polynomial Rank

Exact half-rate independence counts, degree-surplus identities, and
hit-polynomial truncation bounds from
`docs/research/proximity-gap/hit-polynomial-rank.md`.

Main results:
- `hpr_params`: exact half-rate constants `n = 2^30`, `D = 2^29 - 1`,
  `A = 722000000`, `gamma = A - D + 4 = 185129093`, and `705770380 < 722000000`.
- `hpr_indep_counts`: both reported independence lower bounds (`132311264`
  and `662275792`) are strictly positive, and involving `Y_4` boosts the count
  by strictly more than `5x`.
- `hpr_gamma_range`: `gamma = A - D + 4` satisfies `D < A` and `A - D = 185129089`.
- `hpr_convolution_index`: for truncated jet multiplication
  `(C_H * U)_i = sum_{a=0}^i H^{[i-a]} * U_a`, every index pair satisfies
  `(i - a) + a = i`.
- `hpr_weight_nonneg`: for `c_beta = D * |beta| - w_beta`, `w_beta <= 4 * |beta|`
  and `4 <= D` imply `w_beta <= D * |beta|`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the hit-polynomial rank bounds. -/
theorem hpr_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185129093 ∧
      705770380 < A ∧ D < 705770380 := by
  norm_num

/-- Independence counts: involving `Y_4` gives strictly more than `5x` the general count. -/
theorem hpr_indep_counts :
    0 < 132311264 ∧ 5 * 132311264 < 662275792 := by
  decide

/-- Excess agreement identity `A - D = 185129089` and `D < A`. -/
theorem hpr_gamma_range :
    722000000 - (2 ^ 29 - 1) = 185129089 ∧ (2 ^ 29 - 1 : ℕ) < 722000000 := by
  norm_num

/-- Index conservation `(i - a) + a = i` in truncated Hasse-jet convolution. -/
theorem hpr_convolution_index (i a : ℕ) (ha : a ≤ i) :
    (i - a) + a = i := by
  omega

/-- For order-four jets with `D >= 4`, `w_beta <= 4 * |beta|` implies `w_beta <= D * |beta|`. -/
theorem hpr_weight_nonneg (w deg D : ℕ) (hD : 4 ≤ D) (hw : w ≤ 4 * deg) :
    w ≤ D * deg := by
  calc w ≤ 4 * deg := hw
    _ ≤ D * deg := Nat.mul_le_mul_right deg hD

end ArkLib.Research.ProximityGap.Frontier
