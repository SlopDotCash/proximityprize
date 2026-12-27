/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact three-head window at rate one eighth (`rate-eighth-three-head-window.md`)

Standalone Mathlib-only formalization of the `n = 2 ^ 30` window endpoints, interpolation
surpluses, large-polar multiplier positivity, and collinear-head union cap inequalities from
`docs/research/proximity-gap/rate-eighth-three-head-window.md`:

1. **`three_head_window_endpoints`:** verifies at `n = 2 ^ 30`, `k = n / 8`, `d = k - 1`,
   `E = 7 * n / 12 + 1`, `t0 = (n + 5 * d + 21) / 4 + 1`, `U = n - t0`:
   - `E = 626349398`, `U = 637534203`, `U + 1 = 637534204`,
   - `3 * E = 1879048194`, `3 * (U + 1) + 2 = 1912602614`,
   - `3 * (U + 1) + 2 < 2 * n`.
2. **`three_head_interp_surpluses`:** verifies at `n = 2 ^ 30`, `d = n / 8 - 1`,
   `t0 = (n + 5 * d + 21) / 4 + 1`:
   - `224 * n + 1484 * d < 1008 * t0`,
   - `164 * n + 975 * d < 705 * t0`,
   - `13 * n ≤ 32 * t0`,
   - `1000 * (2 * t0) < 814 * n`.
3. **`three_head_large_polar_check`:** verifies:
   - `0 < (70000000 - 209 : ℚ) * (64 / 12 - 27 / 10) - 210 * 64 * 6 - 27 * (64 * 65 / 2)`,
   - `74 * 27 = 1998`,
   - `27 * 210 < 8500`,
   - `27 * 90 + 400 < 8500`.
4. **`three_head_collinear_union`:** verifies at `n = 2 ^ 30`, `d = n / 8 - 1`,
   `t0 = (n + 5 * d + 21) / 4 + 1`:
   - `406 * n < 1000 * (t0 - 7)`,
   - for each `j ∈ {3, 4, 5, 6}`, with `z = 406 / 1000`, `dq = 1 / 8`, `e8 = 75 / 1000`,
     `V = max (j * z - (j * (j - 1) / 2) * dq) ((j * z) ^ 2 / (j * z + j * (j - 1) * dq))`,
     proves `j - (j - 1) * V + (6 - j) * e8 < 7 / 4`.

This file does NOT formalize the plane Bezout elimination, the normalized Hessian charge `(1)`,
the Jacobian-power finite matrix, or `scripts/probes/probe_rate_eighth_three_head_window.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.RateEighthThreeHeadWindow

/-! ### 1. Exact `n = 2 ^ 30` window endpoints and budget interval -/

theorem three_head_window_endpoints :
    let n : ℕ := 2 ^ 30
    let k : ℕ := n / 8
    let d : ℕ := k - 1
    let E : ℕ := 7 * n / 12 + 1
    let t0 : ℕ := (n + 5 * d + 21) / 4 + 1
    let U : ℕ := n - t0
    E = 626349398 ∧
    U = 637534203 ∧
    U + 1 = 637534204 ∧
    3 * E = 1879048194 ∧
    3 * (U + 1) + 2 = 1912602614 ∧
    3 * (U + 1) + 2 < 2 * n := by
  norm_num

/-! ### 2. Double and triple interpolation dimension surpluses -/

theorem three_head_interp_surpluses :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t0 : ℕ := (n + 5 * d + 21) / 4 + 1
    224 * n + 1484 * d < 1008 * t0 ∧
    164 * n + 975 * d < 705 * t0 ∧
    13 * n ≤ 32 * t0 ∧
    1000 * (2 * t0) < 814 * n := by
  norm_num

/-! ### 3. Large-polar multiplier positivity and resultant degree checks -/

theorem three_head_large_polar_check :
    (0 : ℚ) < (70000000 - 209) * (64 / 12 - 27 / 10) - 210 * 64 * 6 - 27 * (64 * 65 / 2) ∧
    74 * 27 = 1998 ∧
    27 * 210 < 8500 ∧
    27 * 90 + 400 < 8500 := by
  norm_num

/-! ### 4. Collinear-head union bound for `j = 3, 4, 5, 6` -/

theorem three_head_collinear_union :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t0 : ℕ := (n + 5 * d + 21) / 4 + 1
    let bound (j : ℚ) : ℚ :=
      let z : ℚ := 406 / 1000
      let dq : ℚ := 1 / 8
      let e8 : ℚ := 75 / 1000
      let V : ℚ := max (j * z - j * (j - 1) / 2 * dq)
        ((j * z) ^ 2 / (j * z + j * (j - 1) * dq))
      j - (j - 1) * V + (6 - j) * e8
    406 * n < 1000 * (t0 - 7) ∧
    bound 3 < 7 / 4 ∧
    bound 4 < 7 / 4 ∧
    bound 5 < 7 / 4 ∧
    bound 6 < 7 / 4 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.RateEighthThreeHeadWindow
