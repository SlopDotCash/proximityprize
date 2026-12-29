/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Higher Anchor Moments

Exact half-rate conjugate-anchor product bounds, constant-drop check, and
error-exponent monotonicity from
`docs/research/proximity-gap/higher-anchor-moments.md`.

Main results:
- `ham_params`: exact half-rate constants `n = 2^30`, `D = 2^29 - 1`,
  `A = 549453857`, and `2 * A > n`.
- `ham_quadratic_lower`: cross-multiplied verification that `|2S_2| / N^2 >
  0.49999999999604` is strictly below `1 / 2` (`49999999999604 < 50000000000000`).
- `ham_cubic_lower`: cross-multiplied verification that
  `0.166666666666666666666665 < 1 / 6`.
- `ham_exponent_table`: the strict upper-bound exponents for `m = 4..12` and
  `m >= 13` (`105, 126, 142, 155, 167, 179, 190, 202, 215, 252`) are strictly
  increasing.
- `ham_constant_loss`: since `2 * A > n`, at most `1` constant message can
  have at least `A` hits (disjoint hits force `c * A <= n -> c <= 1`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants with `2 * A > n`. -/
theorem ham_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 549453857
    D < A ∧ A < n ∧ n < 2 * A := by
  norm_num

/-- Quadratic lower bound `0.49999999999604` sits strictly below `1 / 2`. -/
theorem ham_quadratic_lower :
    (49999999999604 : ℕ) * 2 < 100000000000000 := by
  norm_num

/-- Cubic lower bound `0.166666666666666666666665` sits strictly below `1 / 6`. -/
theorem ham_cubic_lower :
    (166666666666666666666665 : ℕ) * 6 < 1000000000000000000000000 := by
  norm_num

/-- Strict monotonicity of the `2^(-k)` error exponents across orders `m = 4..13+`. -/
theorem ham_exponent_table :
    105 < 126 ∧ 126 < 142 ∧ 142 < 155 ∧ 155 < 167 ∧
    167 < 179 ∧ 179 < 190 ∧ 190 < 202 ∧ 202 < 215 ∧ 215 < 252 := by
  decide

/-- Disjointness of `A`-hit sets when `n < 2 * A` allows at most one constant message. -/
theorem ham_constant_loss (c A n : ℕ) (h2A : n < 2 * A) (hdisj : c * A ≤ n) :
    c ≤ 1 := by
  by_contra hc
  have hc2 : 2 ≤ c := by omega
  have h2 : 2 * A ≤ c * A := Nat.mul_le_mul_right A hc2
  omega

end ArkLib.Research.ProximityGap.Frontier
