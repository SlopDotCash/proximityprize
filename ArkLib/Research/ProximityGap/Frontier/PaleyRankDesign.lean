/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Singular four-site minors on a sampled Paley domain (`paley-rank-design.md`)

Standalone Mathlib-only formalization of the four-site determinant mod-3 criterion, expected
fourth-moment identity, spectral density bounds, and outward-rounded production table from
`docs/research/proximity-gap/paley-rank-design.md`:

1. **`paley_four_site_det_mod3`:** for `r, s, e : ℤ` with `r^2 = 1`, `s^2 = 1`, `e^2 = 1`,
   putting `S = r + s + e * r * s` and `det = 3 - 2 * S`, proves:
   - if `r = e ∧ s = e`, then `S = 3 * e` and `det = 3 - 6 * e` (divisible by `3`);
   - otherwise `S = -e` and `det = 3 + 2 * e` (not divisible by `3`).
   Hence `3 ∣ det ↔ r = e ∧ s = e`.
2. **`paley_expected_fourth_moment`:** over `ℚ`, for `p ≠ 2`, `e^2 = 1`, and
   `θ = (p - 2 - 3 * e) / (4 * (p - 2))`, proves
   `8 * e * (4 * θ * C4 - C4) = -(24 * C4 / (p - 2))`.
3. **`paley_rank_density_bounds`:** over `ℚ`, for `4 ≤ m`,
   `C4 = m * (m - 1) * (m - 2) * (m - 3) / 24`,
   `E = m * (m - 1) * (2 * m - 3) + 8 * (4 * D - C4)`,
   `m * (m - 1)^2 ≤ E`, and `E ≤ Λ^2 * m * (m - 1)`, proves
   `1 / 4 - 3 / (4 * (m - 3)) ≤ D / C4` and
   `D / C4 ≤ 1 / 4 + 3 * (Λ^2 - 2 * m + 3) / (4 * (m - 2) * (m - 3))`.
4. **`paley_rank_design_table`:** verifies all six outward-rounded density endpoints at
   `m = 2^20, 2^24` using `Λ = 197063` and `Λ = 146018`.

This file does NOT formalize the 3-design triple-completion quadratic-character sum, the
hypergeometric variance formula, Chebyshev's tail bound, the certified production operator
norms `197063` and `146018` from `paley-production-spectrum.md`, or
`scripts/probes/probe_paley_rank_design.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRankDesign

/-! ### 1. Four-site determinant criterion modulo 3 -/

theorem paley_four_site_det_mod3 (r s e : ℤ)
    (hr : r ^ 2 = 1) (hs : s ^ 2 = 1) (he : e ^ 2 = 1) :
    let S := r + s + e * r * s
    let det := 3 - 2 * S
    (r = e ∧ s = e → S = 3 * e ∧ det = 3 - 6 * e) ∧
    (¬ (r = e ∧ s = e) → S = -e ∧ det = 3 + 2 * e) ∧
    (3 ∣ det ↔ r = e ∧ s = e) := by
  have hr' : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hr
  have hs' : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have he' : e = 1 ∨ e = -1 := sq_eq_one_iff.mp he
  rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases he' with rfl | rfl <;>
    norm_num

/-! ### 2. Expected fourth-moment simplification -/

theorem paley_expected_fourth_moment (p e C4 : ℚ) (hp : p ≠ 2) (he : e ^ 2 = 1) :
    let θ := (p - 2 - 3 * e) / (4 * (p - 2))
    8 * e * (4 * θ * C4 - C4) = -(24 * C4 / (p - 2)) := by
  dsimp only
  have hne : p - 2 ≠ 0 := sub_ne_zero.mpr hp
  field_simp [hne]
  linear_combination (-24 * C4) * he

/-! ### 3. Punctured density bounds from operator norm -/

theorem paley_rank_density_bounds (m Λ E D : ℚ) (hm : 4 ≤ m)
    (hE : E = m * (m - 1) * (2 * m - 3) +
      8 * (4 * D - m * (m - 1) * (m - 2) * (m - 3) / 24))
    (hlo : m * (m - 1) ^ 2 ≤ E)
    (hhi : E ≤ Λ ^ 2 * m * (m - 1)) :
    let C4 := m * (m - 1) * (m - 2) * (m - 3) / 24
    1 / 4 - 3 / (4 * (m - 3)) ≤ D / C4 ∧
    D / C4 ≤ 1 / 4 + 3 * (Λ ^ 2 - 2 * m + 3) / (4 * (m - 2) * (m - 3)) := by
  dsimp only
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hm3 : 0 < m - 3 := by linarith
  have hm0 : 0 < m := by linarith
  have hC4 : 0 < m * (m - 1) * (m - 2) * (m - 3) / 24 := by positivity
  have hdiff_lo : -(m * (m - 1) * (m - 2)) ≤
      8 * (4 * D - m * (m - 1) * (m - 2) * (m - 3) / 24) := by nlinarith
  have hdiff_hi : 8 * (4 * D - m * (m - 1) * (m - 2) * (m - 3) / 24) ≤
      m * (m - 1) * (Λ ^ 2 - 2 * m + 3) := by nlinarith
  constructor
  · have hq :
        (-3 : ℚ) / (4 * (m - 3)) ≤
          D / (m * (m - 1) * (m - 2) * (m - 3) / 24) - 1 / 4 := by
      rw [div_sub_div _ _ hC4.ne' (by norm_num),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [neg_div] at hq
    linarith
  · have hstep :
        (4 * D - m * (m - 1) * (m - 2) * (m - 3) / 24) ≤
          m * (m - 1) * (Λ ^ 2 - 2 * m + 3) / 8 := by linarith
    have hq :
        D / (m * (m - 1) * (m - 2) * (m - 3) / 24) - 1 / 4 ≤
          3 * (Λ ^ 2 - 2 * m + 3) / (4 * (m - 2) * (m - 3)) := by
      rw [div_sub_div _ _ hC4.ne' (by norm_num)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-! ### 4. Outward-rounded table endpoints at `m = 2^20, 2^24` -/

theorem paley_rank_design_table :
    let m1 : ℚ := 2 ^ 20
    let m2 : ℚ := 2 ^ 24
    let L1 : ℚ := 197063
    let L2 : ℚ := 146018
    24999928 / 100000000 ≤ 1 / 4 - 3 / (4 * (m1 - 3)) ∧
    1 / 4 + 3 * (L1 ^ 2 - 2 * m1 + 3) / (4 * (m1 - 2) * (m1 - 3)) ≤ 27648807 / 100000000 ∧
    1 / 4 + 3 * (L2 ^ 2 - 2 * m1 + 3) / (4 * (m1 - 2) * (m1 - 3)) ≤ 26454232 / 100000000 ∧
    24999995 / 100000000 ≤ 1 / 4 - 3 / (4 * (m2 - 3)) ∧
    1 / 4 + 3 * (L1 ^ 2 - 2 * m2 + 3) / (4 * (m2 - 2) * (m2 - 3)) ≤ 25010339 / 100000000 ∧
    1 / 4 + 3 * (L2 ^ 2 - 2 * m2 + 3) / (4 * (m2 - 2) * (m2 - 3)) ≤ 25005673 / 100000000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyRankDesign
