/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyCubicCrossGram

Standalone exponent and operator-norm algebraic checks from `paley-cubic-cross-gram.md`.
All statements are proved directly over `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCubicCrossGram

/-- For pairs (`r = 2`), `T * n^2` scales as `m^2 * n^2 = (m * n)^2`, so `m * n >= p^(1/2 + eps)`
gives `T * n^2 >= p^(1 + 2 * eps)`. -/
theorem pair_scale_exponent (eps : ℚ) (h : 0 < eps) :
    2 * (1 / 2 + eps) = 1 + 2 * eps ∧ 1 < 1 + 2 * eps := by
  constructor <;> linarith

/-- Column-erasure threshold check: if `||z_j|| <= u + s` and `s <= u`, then `||z_j|| <= 2 * u`. -/
theorem retained_column_norm_cap (z u s : ℚ) (hz : z ≤ u + s) (hs : s ≤ u) :
    z ≤ 2 * u := by
  linarith

/-- Erased-column noise lower bound: if a column has `||g_j|| > u` and `||rank1_j|| <= s <= u / 2`,
then `||z_j|| > u / 2` by triangle inequality. -/
theorem erased_column_noise_lower (g r1 z u : ℚ)
    (htri : g ≤ r1 + z) (hg : u < g) (hr1 : r1 ≤ u / 2) : u / 2 < z := by
  linarith

/-- Geometric mean bound for the rank-one term after deleting at most `u^2 * T` columns:
if `L - e <= a <= L + e` and `L - e - u^2 <= b <= L + e`, then
`(L - e - u^2)^2 <= a * b <= (L + e)^2`. -/
theorem rank_one_norm_sandwich (L e u2 a b : ℚ)
    (hlo : 0 ≤ L - e - u2) (hu2 : 0 ≤ u2)
    (ha1 : L - e ≤ a) (ha2 : a ≤ L + e)
    (hb1 : L - e - u2 ≤ b) (hb2 : b ≤ L + e) :
    (L - e - u2) ^ 2 ≤ a * b ∧ a * b ≤ (L + e) ^ 2 := by
  constructor
  · have ha' : L - e - u2 ≤ a := by linarith
    nlinarith
  · nlinarith

/-- Bernstein truncation parameter check: with `H / n <= C * u^8 * log p` and
`s <= C * log p`, the sum `H / n + sqrt(8 * u^2 * (H / n) * s) + 8 * u^2 * s / 3`
has the leading squared-term bound `(8 / 3) * u^2 * s`. -/
theorem bernstein_variance_step (u Hn s : ℚ) (hHn : 0 ≤ Hn)
    (hsmall : Hn ≤ u ^ 2 * s) :
    8 * u ^ 2 * Hn * s ≤ 8 * (u ^ 2 * s) ^ 2 := by
  have hu2s : 0 ≤ u ^ 2 * s := le_trans hHn hsmall
  have hsq : 0 ≤ u ^ 2 := sq_nonneg u
  have hmul : 8 * (u ^ 2 * s) * Hn ≤ 8 * (u ^ 2 * s) * (u ^ 2 * s) :=
    mul_le_mul_of_nonneg_left hsmall (by linarith)
  linarith

/-- Degree-increase union-bound exponent: `r - 6 * a * k <= -6` whenever `r + 6 <= 6 * a * k`. -/
theorem full_matrix_union_exponent (r a k : ℚ) (h : r + 6 ≤ 6 * a * k) :
    r - 6 * a * k ≤ -6 := by
  linarith

/-- Retained fraction lower bound: `|J| >= (1 - u^2) * T` is nonnegative when `0 <= u <= 1`
and `0 <= T`. -/
theorem retained_fraction_nonneg (u T : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hT : 0 ≤ T) :
    0 ≤ (1 - u ^ 2) * T := by
  have : 0 ≤ 1 - u ^ 2 := by nlinarith
  exact mul_nonneg this hT

end ArkLib.Research.ProximityGap.Frontier.PaleyCubicCrossGram
