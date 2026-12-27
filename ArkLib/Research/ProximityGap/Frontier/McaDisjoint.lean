/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A single squarefree external product on the full rectangle (`mca-disjoint.md`)

Standalone Mathlib-only formalization of the Hessian convexity identity and exponential/fraction
bounds from `docs/research/proximity-gap/mca-disjoint.md`:

1. **`hessian_xpow_inv_one_add_y`:** over `ℚ`, for `n : ℕ` with `2 ≤ n`, `0 ≤ x`, and `0 ≤ y`,
   verifies the exact algebraic second-partial Hessian entries of `f(x, y) = x^n / (1 + y)`:
   - `f_xx = n * (n - 1) * x^(n - 2) / (1 + y) ≥ 0`,
   - `f_yy = 2 * x^n / (1 + y)^3 ≥ 0`,
   - `f_xy = -n * x^(n - 1) / (1 + y)^2`,
   - `f_xx * f_yy - f_xy^2 = n * (n - 2) * x^(2 * n - 2) / (1 + y)^4 ≥ 0`.
2. **`mca_disjoint_bounds`:** at `n = 2^30`, `d = n / 2 - 1`, `t = 597500238`, `g = 46276840`,
   proves:
   - `476241586 + t = n` and `g < d`,
   - `(99 / 100 : ℚ)^100 < 1 / 2` and `(56 / 100 : ℚ)^2 < 1 / 2`,
   - both the hit fraction and the miss fraction shifted by `1 / 1000` are strictly below
     `56 / 100`: `t / n + 1 / 1000 < 56 / 100` and `(1 - t / n) + 1 / 1000 < 56 / 100`,
   - `0 < 1 - (12116 / 1000) / n` and `1 + 1224 / 100 > 0`.

This file does NOT formalize the spanning-forest extraction, random-anchor conditional Jensen
inequality, Bernoulli block calculation, or `scripts/probes/probe_mca_disjoint.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaDisjoint

/-! ### 1. Exact Hessian determinant of `x^n / (1 + y)` -/

theorem hessian_xpow_inv_one_add_y (n : ℕ) (x y : ℚ) (hn : 2 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let fxx := (n : ℚ) * (n - 1 : ℚ) * x ^ (n - 2) / (1 + y)
    let fyy := 2 * x ^ n / (1 + y) ^ 3
    let fxy := -((n : ℚ) * x ^ (n - 1) / (1 + y) ^ 2)
    0 ≤ fxx ∧ 0 ≤ fyy ∧
    fxx * fyy - fxy ^ 2 = (n : ℚ) * (n - 2 : ℚ) * x ^ (2 * n - 2) / (1 + y) ^ 4 ∧
    0 ≤ fxx * fyy - fxy ^ 2 := by
  dsimp only
  have h1y : 0 < 1 + y := by linarith
  have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hn2 : (0 : ℚ) ≤ (n : ℚ) - 2 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hfxx : 0 ≤ (n : ℚ) * ((n : ℚ) - 1) * x ^ (n - 2) / (1 + y) := by positivity
  have hfyy : 0 ≤ 2 * x ^ n / (1 + y) ^ 3 := by positivity
  have hdet :
      ((n : ℚ) * ((n : ℚ) - 1) * x ^ (n - 2) / (1 + y)) * (2 * x ^ n / (1 + y) ^ 3) -
        (-((n : ℚ) * x ^ (n - 1) / (1 + y) ^ 2)) ^ 2 =
      (n : ℚ) * ((n : ℚ) - 2) * x ^ (2 * n - 2) / (1 + y) ^ 4 := by
    have hexp1 : x ^ (n - 2) * x ^ n = x ^ (2 * n - 2) := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : (x ^ (n - 1)) ^ 2 = x ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    field_simp [h1y.ne']
    have hlhs : ((n : ℚ) - 1) * x ^ (n - 2) * 2 * x ^ n =
        2 * ((n : ℚ) - 1) * (x ^ (n - 2) * x ^ n) := by ring
    rw [hlhs, hexp1, hexp2]
    ring
  refine ⟨hfxx, hfyy, hdet, ?_⟩
  rw [hdet]
  positivity

/-! ### 2. Exponential and hit/miss fraction bounds -/

theorem mca_disjoint_bounds :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 2 - 1
    let t : ℕ := 597500238
    let g : ℕ := 46276840
    476241586 + t = n ∧
    g < d ∧
    (99 / 100 : ℚ) ^ 100 < 1 / 2 ∧
    (56 / 100 : ℚ) ^ 2 < 1 / 2 ∧
    (t : ℚ) / (n : ℚ) + 1 / 1000 < 56 / 100 ∧
    (1 - (t : ℚ) / (n : ℚ)) + 1 / 1000 < 56 / 100 ∧
    0 < 1 - (12116 / 1000 : ℚ) / (n : ℚ) ∧
    (0 : ℚ) < 1 + 1224 / 100 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaDisjoint
