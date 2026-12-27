/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Repairing the reserved weight-eight coefficient comparison (`reserved-eight.md`)

Standalone Mathlib-only formalization of the convex-rank supporting-line bound, the price guard
inequalities for all three actual grades `mu ∈ {50, 51, 52}`, the cap inequalities
`W <= 237675`, `V <= 430090`, and the positive normalized margin comparisons from
`docs/research/proximity-gap/reserved-eight.md`:

1. **`supporting_line_rank_bound`:** for any `g : ℕ`, `s o : ℤ`, and convex function `R' : ℕ → ℤ`
   with `R' (m - g) ≥ R' (m - 17) - s * (g - 17)` (for `17 ≤ g`) and `R' (m - g) ≥ R' (m - 17) +
   s * (17 - g)` (for `g ≤ 17`, i.e., `s` is a subgradient of `R'` at `m - 17`), proves:
   `R - R' (m - g) ≤ (R - R' (m - 17) - 17 * s) + s * g`.
2. **`reserved_eight_price_guards`:** with `M = 10 ^ 8`, verifies for all three rows:
   - `mu = 50`: `cp = 154686159`, `pp = 4070689`, `margin = 706447`,
   - `mu = 51`: `cp = 154686324`, `pp = 4070693`, `margin = 538102`,
   - `mu = 52`: `cp = 154686489`, `pp = 4070697`, `margin = 369948`,
   that `M ≤ cp`, `0 ≤ 24 * pp`, `24 * pp ≤ cp`, and `0 < margin` (and `margin` decreases strictly
   across `50 -> 51 -> 52`).
3. **`reserved_eight_cap_and_endpoint`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`,
   `A = 722293000`, `C = 517811252`, `(m, W, V, c, Hcap) = (263625, 230935, 357407, 48481,
   792000)`:
   - `W ≤ 237675` and `V ≤ 430090`,
   - `C < A`, `A < n`, `2 * 52 ≤ Hcap`, `17 < m`,
   - `cp` step arithmetic: `154686324 - 154686159 = 165` and `154686489 - 154686324 = 165`.

This file does NOT formalize the 1,992 Newton state inventory, the triangular rank formula, the
cone specializations, or `scripts.probes.fourth_order_lists.reserved_eight`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ReservedEight

/-! ### 1. Supporting-line upper bound on `R - R'(m - g)` -/

theorem supporting_line_rank_bound (R Rm17 Rmg s g : ℤ)
    (hsub : Rm17 - s * (g - 17) ≤ Rmg) :
    R - Rmg ≤ (R - Rm17 - 17 * s) + s * g := by
  linarith

/-! ### 2. Price guards and margin positivity for `mu ∈ {50, 51, 52}` -/

theorem reserved_eight_price_guards :
    let M : ℕ := 10 ^ 8
    (M ≤ 154686159 ∧ 24 * 4070689 ≤ 154686159 ∧ 0 < 706447) ∧
    (M ≤ 154686324 ∧ 24 * 4070693 ≤ 154686324 ∧ 0 < 538102) ∧
    (M ≤ 154686489 ∧ 24 * 4070697 ≤ 154686489 ∧ 0 < 369948) ∧
    (369948 < 538102 ∧ 538102 < 706447) ∧
    (154686324 - 154686159 = 165 ∧ 154686489 - 154686324 = 165) := by
  norm_num

/-! ### 3. Parameter and cap comparisons at `n = 2 ^ 30` -/

theorem reserved_eight_cap_and_endpoint :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 722293000
    let C : ℕ := 517811252
    230935 ≤ 237675 ∧
    357407 ≤ 430090 ∧
    17 < 263625 ∧
    2 * 52 ≤ 792000 ∧
    C < A ∧
    A < n ∧
    2 ^ 29 - 1 = 536870911 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ReservedEight
