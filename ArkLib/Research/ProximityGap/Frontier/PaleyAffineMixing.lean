/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Dispersion under independent affine interpolation (`paley-affine-mixing.md`)

Standalone Mathlib-only formalization of the exponent windows for the balanced `2 / 7` step, the
`b = 3 * α / 2` iteration gain `-α / 6`, the positive-cubic-bit `1 / 5` threshold window, and the
one-identified-endpoint `1 / 3` exponent bound from
`docs/research/proximity-gap/paley-affine-mixing.md`:

1. **`affine_mixing_balanced_exp`:** for `α b : ℝ` with `b < min (7 * α / 4) (1 / 6 + 7 * α / 6)`,
   proves `(2 / 3 : ℝ) * b - (7 / 6) * α + max (2 * b - 1) 0 / 6 < 0`.
2. **`affine_mixing_two_sevenths`:** for `α : ℝ`:
   - `2 / 7 < α → 1 / 2 < min (7 * α / 4) (1 / 6 + 7 * α / 6)`,
   - `(2 / 3 : ℝ) * (3 * α / 2) - (7 / 6) * α = -α / 6`.
3. **`affine_mixing_cubic_threshold`:** for `α b : ℝ`:
   - `1 / 5 < α → 1 / 2 < min (5 * α / 2) (1 / 6 + 5 * α / 3)`,
   - `b < min (5 * α / 2) (1 / 6 + 5 * α / 3) → 2 * b / 3 - 5 * α / 3 + max (2 * b - 1) 0 / 6 < 0`.
4. **`affine_mixing_endpoint_exp`:** for `α b0 : ℝ` with `1 / 3 < α` and `b0 < 3 * α / 2`,
   proves `1 / 2 < 3 * α / 2` and `b0 / 2 - 3 * α / 4 < 0`.

This file does NOT formalize Lewko's point-line incidence bound, Holder moment bounds, the complete
Weil bound, or the positive-cubic-bit conditioning argument.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyAffineMixing

/-! ### 1. Balanced `2 / 7` exponent negativity -/

theorem affine_mixing_balanced_exp (α b : ℝ)
    (hb : b < min (7 * α / 4) (1 / 6 + 7 * α / 6)) :
    (2 / 3 : ℝ) * b - (7 / 6) * α + max (2 * b - 1) 0 / 6 < 0 := by
  have h1 : b < 7 * α / 4 := lt_of_lt_of_le hb (min_le_left _ _)
  have h2 : b < 1 / 6 + 7 * α / 6 := lt_of_lt_of_le hb (min_le_right _ _)
  by_cases hm : 2 * b - 1 ≤ 0
  · rw [max_eq_right hm]; linarith
  · rw [max_eq_left (le_of_not_ge hm)]; linarith

/-! ### 2. Threshold `α > 2 / 7` and iteration step `b = 3 * α / 2` -/

theorem affine_mixing_two_sevenths (α : ℝ) :
    (2 / 7 < α → (1 / 2 : ℝ) < min (7 * α / 4) (1 / 6 + 7 * α / 6)) ∧
    (2 / 3 : ℝ) * (3 * α / 2) - (7 / 6) * α = -α / 6 := by
  exact ⟨fun hα => lt_min (by linarith) (by linarith), by ring⟩

/-! ### 3. Conditioned cubic-bit threshold `α > 1 / 5` -/

theorem affine_mixing_cubic_threshold (α b : ℝ) :
    (1 / 5 < α → (1 / 2 : ℝ) < min (5 * α / 2) (1 / 6 + 5 * α / 3)) ∧
    (b < min (5 * α / 2) (1 / 6 + 5 * α / 3) →
      2 * b / 3 - 5 * α / 3 + max (2 * b - 1) 0 / 6 < 0) := by
  refine ⟨fun hα => lt_min (by linarith) (by linarith), fun hb => ?_⟩
  have h1 : b < 5 * α / 2 := lt_of_lt_of_le hb (min_le_left _ _)
  have h2 : b < 1 / 6 + 5 * α / 3 := lt_of_lt_of_le hb (min_le_right _ _)
  by_cases hm : 2 * b - 1 ≤ 0
  · rw [max_eq_right hm]; linarith
  · rw [max_eq_left (le_of_not_ge hm)]; linarith

/-! ### 4. Identified-endpoint threshold `α > 1 / 3` -/

theorem affine_mixing_endpoint_exp (α b0 : ℝ)
    (hα : 1 / 3 < α) (hb0 : b0 < 3 * α / 2) :
    (1 / 2 : ℝ) < 3 * α / 2 ∧ b0 / 2 - 3 * α / 4 < 0 := by
  exact ⟨by linarith, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyAffineMixing
