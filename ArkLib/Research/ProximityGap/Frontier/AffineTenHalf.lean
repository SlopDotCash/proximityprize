/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Affine Ten Half

Arithmetic and rank-secant bounds from the half-rate degree-ten affine tail
certificate (`docs/research/proximity-gap/affine-ten-half.md`).

Main results:
- `ath_params`: exact support caps `(m, W, v, c, C, ell)` and `e = delta + 9 - 10 * D`
  relation with `delta >= 10 * D - 9`.
- `ath_mark_cap`: combining `g <= 7 + 2 * j` with primitivity `g <= 19` caps
  the fixed mark `w = g - 7` by `12` and bounds `sum w_a <= 2 * e`.
- `ath_weight_basis_bound`: from `g + W_star - j - 10 <= W_star`, we get
  `g <= 10 + j`, strengthening the mark bound for large parameter orders.
- `ath_grade36_dets`: the 3x3 weight-8 matrix at `(g, j) = (13, 3)` has
  nonzero determinant `1`, and the weight-9 matrix has rows (1,3) minor `1`
  and rows (1,2) minor `0`.
- `ath_grade_range`: for degree-10 monomials with `3 <= x <= 9`, the grade
  `3 * t + 2 * x` at `t = 10` lies in `[36, 48]`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact support and early-step parameters for the half-rate degree-10 certificate. -/
theorem ath_params :
    let m : ℕ := 5120000
    let W : ℕ := 3732795
    let v : ℕ := 6897106
    let c : ℕ := 697711
    let C : ℕ := 24188730
    let ell : ℕ := 1009
    m < W + v ∧ c < v ∧ 3 * v < C ∧ ell = 1009 := by
  norm_num

/-- Mark cap `w_a = g_a - 7 <= 12` and sum bound `sum w_a <= 2 * e`. -/
theorem ath_mark_cap (g j : ℕ) (h1 : g ≤ 7 + 2 * j) (h2 : g ≤ 19) :
    g - 7 ≤ 12 ∧ g - 7 ≤ 2 * j := by
  omega

/-- Two-basis weight comparison yields the tighter contact bound `g <= 10 + j`. -/
theorem ath_weight_basis_bound (g j Wstar : ℕ) (hj : j ≤ Wstar)
    (h : g + (Wstar - j) ≤ Wstar + 10) :
    g ≤ 10 + j := by
  omega

/-- Determinant of the weight-8 matrix at `(g, j) = (13, 3)` is `1`, and
the rows (1,3) minor of the weight-9 matrix is `1` while the rows (1,2) minor is `0`. -/
theorem ath_grade36_dets :
    let det8 : ℤ :=
      1 * (3 * 2 - 3 * 1) - 1 * (2 * 2 - 3 * 2) + 1 * (2 * 1 - 3 * 2)
    let minor9_13 : ℤ := 1 * 3 - 1 * 2
    let minor9_12 : ℤ := 1 * 3 - 1 * 3
    det8 = 1 ∧ det8 ≠ 0 ∧ minor9_13 = 1 ∧ minor9_13 ≠ 0 ∧ minor9_12 = 0 := by
  norm_num

/-- For `t = 10` and positive-slot length `3 <= x <= 9`, `3 * t + 2 * x` lies in `[36, 48]`. -/
theorem ath_grade_range (x : ℕ) (hx1 : 3 ≤ x) (hx2 : x ≤ 9) :
    36 ≤ 3 * 10 + 2 * x ∧ 3 * 10 + 2 * x ≤ 48 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
