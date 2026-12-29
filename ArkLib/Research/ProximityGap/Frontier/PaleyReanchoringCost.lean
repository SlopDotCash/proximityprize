/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Cost of Replacing a Paley Column by an Auxiliary Column

Core algebraic and norm inequalities from `paley-reanchoring-cost.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyReanchoringCost

/-- Cross-ratio splitting identity in any commutative group with zero:
when `u_b, u_s, u_t` are nonzero, `(u_b / u_t) * ((u_b / u_s) / (u_b / u_t)) = u_b / u_s`. -/
theorem cross_ratio_split {K : Type*} [Field K] {ub us ut : K}
    (hb : ub ≠ 0) (hs : us ≠ 0) (ht : ut ≠ 0) :
    (ub / ut) * ((ub / us) / (ub / ut)) = ub / us := by
  field_simp

/-- Squared residual norm identity: if `||f||^2 = 1`, `<P, chi> = m`, and
`||P||^2 <= m`, then `||f - ((1 - m) * chi + 0)||` via
`||g||^2 = ||P - m * chi||^2 = ||P||^2 - m^2 <= m * (1 - m)`. -/
theorem residual_norm_sq_bound {p2 m : ℝ} (hP : p2 ≤ m) :
    p2 - m ^ 2 ≤ m * (1 - m) := by
  linarith

/-- Nonnegativity of the quadratic component `(1 - mH) * (1 - mJ)` for
`mH, mJ ∈ [0, 1]`. -/
theorem quadratic_component_nonneg {mH mJ : ℝ}
    (hH : mH ≤ 1) (hJ : mJ ≤ 1) :
    0 ≤ (1 - mH) * (1 - mJ) := by
  exact mul_nonneg (by linarith) (by linarith)

/-- Squared Cauchy bound on the remainder term `R(X)`:
`R_norm^2 <= mH * (1 - mH) * mJ * (1 - mJ)` when `gH2 <= mH * (1 - mH)`
and `gJ2 <= mJ * (1 - mJ)`. -/
theorem remainder_cauchy_sq {gH2 gJ2 mH mJ : ℝ}
    (hgH0 : 0 ≤ gH2) (hgJ0 : 0 ≤ gJ2)
    (hH : gH2 ≤ mH * (1 - mH)) (hJ : gJ2 ≤ mJ * (1 - mJ)) :
    gH2 * gJ2 ≤ mH * (1 - mH) * (mJ * (1 - mJ)) := by
  exact mul_le_mul hH hJ hgJ0 (le_trans hgH0 hH)

/-- Jacobi mass upper bound check: for `p >= 2` and `|H| <= p - 1`,
`p * |H| / (p - 1)^2 <= 1` when `|H| <= (p - 1)^2 / p`. -/
theorem jacobi_mass_le_one {p H : ℝ} (hp : 1 < p) (hH : p * H ≤ (p - 1) ^ 2) :
    p * H / (p - 1) ^ 2 ≤ 1 := by
  have hden : 0 < (p - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_one hden]
  exact hH

end ArkLib.Research.ProximityGap.Frontier.PaleyReanchoringCost
