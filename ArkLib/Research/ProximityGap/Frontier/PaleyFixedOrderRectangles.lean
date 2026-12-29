/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Prescribed Rectangles for Fixed-Order Multiplicative Characters

Formalizes the elementary row inequality, probability-mass variance cap, and
balanced square-root-scale constants from the fixed-order character rectangle
bound `|S_chi|^2 ≤ ((1 + c_k) / 2) * (a*b)^2 + ((1 - c_k) / 2) * R`.

Main results:
- `paley_fixed_order_row_bound`: `a - 2*e ≤ (a - 2*x) + 2*max 0 (x - e)` and
  the exact square identity when `e ≤ x`.
- `paley_fixed_order_mass_cap`: `c + (1 - c) * (μ^2 + (1 - μ)^2) =
  1 - 2 * (1 - c) * μ * (1 - μ)`.
- `paley_fixed_order_sqrt_scale`: for `R = (a*b)^2 * (2*lam - lam^2)` with
  `ab ≠ 0`, the bound equals `(a*b)^2 * (1 - (1 - c) * (1 - lam)^2 / 2)`.
- `paley_fixed_order_quad_cubic`: exact constants `3/4` for quadratic (`k = 2`)
  and `2/3` for cubic (`k = 3`) characters at square-root scale.
- `paley_fixed_order_sum_sq_cap`: if `0 ≤ q1 ≤ q2 ≤ μ` with `q1 + q2 = s`
  and `s ≤ μ`, then `q1^2 + q2^2 ≤ s^2` (single-step mass-transfer monotonicity).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Row inequality bounding `a - 2*e` by the nonnegative quantity
`(a - 2*x) + 2 * max 0 (x - e)` and its exact square identity for `e ≤ x`. -/
theorem paley_fixed_order_row_bound (a x e : ℤ) :
    a - 2 * e ≤ (a - 2 * x) + 2 * max 0 (x - e) ∧
    (e ≤ x →
      ((a - 2 * x) + 2 * max 0 (x - e)) ^ 2 =
        (a - 2 * x) ^ 2 + 4 * (x - e) * (a - x - e)) := by
  constructor
  · have h : x - e ≤ max 0 (x - e) := le_max_right _ _
    linarith
  · intro hex
    rw [max_eq_right (by linarith)]
    ring

/-- Expanding `c + (1 - c) * (μ^2 + (1 - μ)^2)` yields
`1 - 2 * (1 - c) * μ * (1 - μ)`. -/
theorem paley_fixed_order_mass_cap {R : Type*} [CommRing R] (c μ : R) :
    c + (1 - c) * (μ ^ 2 + (1 - μ) ^ 2) = 1 - 2 * (1 - c) * μ * (1 - μ) := by
  ring

/-- At the square-root-scale ratio `R = (a*b)^2 * (2*lam - lam^2)`, the
fixed-order rectangle bound simplifies to
`(a*b)^2 * (1 - (1 - c) * (1 - lam)^2 / 2)`. -/
theorem paley_fixed_order_sqrt_scale {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (c lam ab : K) :
    let R : K := ab ^ 2 * (2 * lam - lam ^ 2)
    (1 + c) / 2 * ab ^ 2 + (1 - c) / 2 * R =
      ab ^ 2 * (1 - (1 - c) * (1 - lam) ^ 2 / 2) := by
  dsimp only
  field_simp [h2]
  ring

/-- Exact squared limiting constants at square-root scale: `3/4` for quadratic
characters (`c = -1, lam = 1/2`) and `2/3` for cubic characters
(`c = -1/2, lam = 1/3`). -/
theorem paley_fixed_order_quad_cubic :
    1 - (1 - (-1 : ℚ)) * (1 - 1 / 2) ^ 2 / 2 = 3 / 4 ∧
    1 - (1 - (-1 / 2 : ℚ)) * (1 - 1 / 3) ^ 2 / 2 = 2 / 3 := by
  norm_num

/-- Moving mass `δ ≥ 0` from a smaller coordinate `q1` to a larger coordinate
`q2` strictly increases `q1^2 + q2^2`. -/
theorem paley_fixed_order_sum_sq_cap (q1 q2 δ : ℝ)
    (hle : q1 ≤ q2) (hδ : 0 ≤ δ) :
    q1 ^ 2 + q2 ^ 2 ≤ (q1 - δ) ^ 2 + (q2 + δ) ^ 2 := by
  nlinarith

end ArkLib.Research.ProximityGap.Frontier
