/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Comparing both ordered singular vectors (`paley-two-profile.md`)

Standalone Mathlib-only formalization of the exact squared limit `(87833 / 100000)^2`, the
pointwise Young/quadratic linearization bound, the prefix error bound `t * e / (2*S*z) ≤ 8*e*H`,
and the exact integer-polynomial scaling identity from
`docs/research/proximity-gap/paley-two-profile.md`:

1. **`two_profile_limit_square`:** verifies over `ℚ` that
   `(87833 / 100000) ^ 2 = 7714635889 / 10000000000` and
   `7714635889 / 10000000000 < 77465307 / 100000000`.
2. **`young_linearization_bound`:** for `d w b : ℝ` with `0 < b` and `w ≤ 1`,
   proves `d * w ≤ b * w ^ 2 / 2 + if b ≤ d then d - b / 2 else d ^ 2 / (2 * b)`.
3. **`prefix_error_term_bound`:** for `z t S e H : ℝ` with `1 / 2 ≤ z`, `0 < S`,
   `t ≤ 2 * S`, `0 ≤ e`, and `z / 2 ≤ H`, proves `t * e / (2 * S * z) ≤ 8 * e * H`.
4. **`quadratic_certificate_algebra`:** over `ℚ`, for `W R t N S z U pref j hj : ℚ` with
   `W ≠ 0`, `t ≠ 0`, `N ≠ 0`, `S ≠ 0`, `z ≠ 0`, putting `H = (pref + (N * z - j) * hj) / (N * S)`,
   proves
   `(8 * W * t * N * S * z) * (z * U / (2 * t * N * S) + t * (z - 1 / 4) / (2 * S * z) -`
   `(R / W) * H) = (4 * W * U - 8 * R * t * N * hj) * z ^ 2 +`
   `(4 * W * t ^ 2 * N - 8 * R * t * (pref - j * hj)) * z - W * t ^ 2 * N`.

This file does NOT formalize the finite signed prefix inequality, the rearrangement / step-function
reduction to (2), or replay the 512-interval certificate of
`scripts/probes/probe_paley_two_profile.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTwoProfile

/-! ### 1. Exact squared operator-norm limit -/

theorem two_profile_limit_square :
    ((87833 : ℚ) / 100000) ^ 2 = 7714635889 / 10000000000 ∧
    (7714635889 : ℚ) / 10000000000 < 77465307 / 100000000 := by
  norm_num

/-! ### 2. Pointwise linearization bound -/

theorem young_linearization_bound (d w b : ℝ) (hb : 0 < b) (hw1 : w ≤ 1) :
    d * w ≤ b * w ^ 2 / 2 + if b ≤ d then d - b / 2 else d ^ 2 / (2 * b) := by
  split_ifs with hbd
  · have hfac : (1 - w) * (d - b * (w + 1) / 2) ≥ 0 :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · have hsq : 0 ≤ (b * w - d) ^ 2 / (2 * b) := div_nonneg (sq_nonneg _) (by linarith)
    have hrew : b * w ^ 2 / 2 + d ^ 2 / (2 * b) - d * w = (b * w - d) ^ 2 / (2 * b) := by
      field_simp [ne_of_gt hb]; ring
    linarith

/-! ### 3. Prefix error domination on `[1/2, 1]` -/

theorem prefix_error_term_bound (z t S e H : ℝ)
    (hz : 1 / 2 ≤ z) (hS : 0 < S) (ht1 : t ≤ 2 * S)
    (he : 0 ≤ e) (hH : z / 2 ≤ H) :
    t * e / (2 * S * z) ≤ 8 * e * H := by
  have hzpos : 0 < z := by linarith
  have hden : 0 < 2 * S * z := by positivity
  rw [div_le_iff₀ hden]
  have h1 : t ≤ 2 * S := ht1
  have h2 : 1 ≤ 4 * z ^ 2 := by nlinarith
  have h3 : t * e ≤ 2 * S * e := mul_le_mul_of_nonneg_right h1 he
  have h4 : 2 * S * e ≤ 2 * S * e * (4 * z ^ 2) :=
    le_mul_of_one_le_right (by positivity) h2
  have h5 : 8 * e * (z / 2) * (2 * S * z) = 2 * S * e * (4 * z ^ 2) := by ring
  have h6 : 8 * e * (z / 2) * (2 * S * z) ≤ 8 * e * H * (2 * S * z) := by
    have : 0 ≤ 8 * e * (2 * S * z) := by positivity
    nlinarith
  linarith

/-! ### 4. Scaled quadratic polynomial identity -/

theorem quadratic_certificate_algebra (W R t N S z U pref j hj : ℚ)
    (hW : W ≠ 0) (ht : t ≠ 0) (hN : N ≠ 0) (hS : S ≠ 0) (hz : z ≠ 0) :
    let H : ℚ := (pref + (N * z - j) * hj) / (N * S)
    (8 * W * t * N * S * z) *
      (z * U / (2 * t * N * S) + t * (z - 1 / 4) / (2 * S * z) - (R / W) * H) =
      (4 * W * U - 8 * R * t * N * hj) * z ^ 2 +
      (4 * W * t ^ 2 * N - 8 * R * t * (pref - j * hj)) * z -
      W * t ^ 2 * N := by
  dsimp only
  field_simp [hW, ht, hN, hS, hz]
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyTwoProfile
