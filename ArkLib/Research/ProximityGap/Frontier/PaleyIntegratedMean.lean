/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Integrating the opposite prefix constraint (`paley-integrated-mean.md`)

Standalone Mathlib-only formalization of the rational parameter inequalities, the coercivity
bound `w(a) - θ > 0`, the lower bound `-a + 2 * 0.608 - 0.867 > -0.325`, the rational lower
certificate comparison against `δ = 0.000036431`, and positivity of the finite-size error term
`e` from `docs/research/proximity-gap/paley-integrated-mean.md`:

1. **`integrated_mean_params`:** for `a = 6567/10000`, `k = 4 * (a - 1/2) * (1 - a)`,
   `w t = 4 * t - 2 - k`, `R = 614056/1000000`, `δ = 614092431/1000000000 - R`, proves:
   - `δ = 36431 / 1000000000`,
   - `864 / 1000 < R + 1 / 4`,
   - `41 / 100 < w a`,
   - `(365 / 1000 + 10 / 1000) ^ 2 + 3 / 10000 < 141 / 1000`,
   - `δ < 184529037130861 / 5000000000000000000`.
2. **`integrated_mean_slope_coercivity`:** for `a = 6567/10000`, `k = 4 * (a - 1/2) * (1 - a)`,
   `θ = 35/100`, proves `0 < (4 * a - 2 - k) - θ` and
   `82 / 100 < 3 / 2 - a`.
3. **`integrated_mean_wx_lower`:** proves `-325 / 1000 < -6567 / 10000 + 2 * (608 / 1000) -
   867 / 1000` and `0 < (184529037130861 / 5000000000000000000 : ℚ) - 36431 / 1000000000`.
4. **`integrated_mean_error_pos`:** for `m n p : ℕ` with `4 ≤ m`, `4 ≤ n`, proves:
   `0 < max (((p : ℚ) - 1) / (2 * (m : ℚ) * (n : ℚ)) - 1 / 2) 0 +
     1 / (2 * ((min m n : ℕ) : ℚ)) + 1 / (((min m n : ℕ) : ℚ) ^ 2)`.

This file does NOT formalize the prefix-mean integration switch, the piecewise-quadratic cell
minimization over all grid cells, or `scripts/probes/probe_paley_integrated_mean.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyIntegratedMean

/-! ### 1. Numerical budget and certificate comparison -/

theorem integrated_mean_params :
    let a : ℚ := 6567 / 10000
    let k : ℚ := 4 * (a - 1 / 2) * (1 - a)
    let R : ℚ := 614056 / 1000000
    let δ : ℚ := 614092431 / 1000000000 - R
    δ = 36431 / 1000000000 ∧
    864 / 1000 < R + 1 / 4 ∧
    41 / 100 < 4 * a - 2 - k ∧
    (365 / 1000 + 10 / 1000 : ℚ) ^ 2 + 3 / 10000 < 141 / 1000 ∧
    δ < 184529037130861 / 5000000000000000000 := by
  norm_num

/-! ### 2. Quadratic coercivity `w(a) - θ > 0` and grid endpoint check -/

theorem integrated_mean_slope_coercivity :
    let a : ℚ := 6567 / 10000
    let k : ℚ := 4 * (a - 1 / 2) * (1 - a)
    let θ : ℚ := 35 / 100
    0 < (4 * a - 2 - k) - θ ∧
    82 / 100 < (3 / 2 : ℚ) - a := by
  norm_num

/-! ### 3. Energy deficit lower bound constant and strict certificate gap -/

theorem integrated_mean_wx_lower :
    (-325 / 1000 : ℚ) < -6567 / 10000 + 2 * (608 / 1000) - 867 / 1000 ∧
    (0 : ℚ) < 184529037130861 / 5000000000000000000 - 36431 / 1000000000 := by
  norm_num

/-! ### 4. Strict positivity of the finite-size error term `e` -/

theorem integrated_mean_error_pos (m n p : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    0 < max (((p : ℚ) - 1) / (2 * (m : ℚ) * (n : ℚ)) - 1 / 2) 0 +
      1 / (2 * ((min m n : ℕ) : ℚ)) + 1 / (((min m n : ℕ) : ℚ) ^ 2) := by
  have hmin : (4 : ℚ) ≤ ((min m n : ℕ) : ℚ) := by exact_mod_cast le_min hm hn
  have h1 : (0 : ℚ) ≤ max (((p : ℚ) - 1) / (2 * (m : ℚ) * (n : ℚ)) - 1 / 2) 0 :=
    le_max_right _ _
  have h2 : (0 : ℚ) < 1 / (2 * ((min m n : ℕ) : ℚ)) := by positivity
  have h3 : (0 : ℚ) < 1 / (((min m n : ℕ) : ℚ) ^ 2) := by positivity
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyIntegratedMean
