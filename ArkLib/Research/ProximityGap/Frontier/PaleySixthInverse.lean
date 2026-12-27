/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The inverse problem for the sixth moment of Paley differences (`paley-sixth-inverse.md`)

Standalone Mathlib-only formalization of the truncation parameter balance `λ * H = 1`, the
bipartite graph cleanup identity `δ^2 * s^2 - 64 * (δ^2 / 128) * s^2 = δ^2 * s^2 / 2`, the
overlap threshold positivity `0 < 2 / ρ ^ 2` with `N ^ 2 ≤ p`, and the exponent inequality
`2 * α < 1` from
`docs/research/proximity-gap/paley-sixth-inverse.md`:

1. **`sixth_inverse_tail_balance`:** for `η c : ℝ` with `0 < η`, `η ≤ 1`, `0 < c`, `c ≤ 1`,
   setting `lam = c * η ^ 3` and `H = 1 / lam`, proves `0 < lam`, `lam ≤ 1`, `1 ≤ H`, and
   `lam * H = 1`.
2. **`sixth_inverse_graph_cleanup`:** for `δ s : ℝ` with `0 < δ`, setting `θ = δ ^ 2 / 128`,
   proves `0 < θ` and `δ ^ 2 * s ^ 2 - 64 * θ * s ^ 2 = δ ^ 2 * s ^ 2 / 2`.
3. **`sixth_inverse_overlap_bound`:** for `ρ : ℝ` with `0 < ρ`, proves `0 < 2 / ρ ^ 2`, and for
   `N p : ℕ` with `N ^ 2 ≤ p`, setting `L = N ^ 2`, proves `L ≤ p`.
4. **`sixth_inverse_rearrangement_exp`:** for `α : ℝ` with `α < 1 / 2`, proves `0 < 1 - 2 * α`
   and `2 * α < 1`.

This file does NOT formalize the ratio distribution rearrangement inequality, the Holder triple
convolution bound, Plunnecke-Ruzsa, or Lewko's point-line incidence estimate.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySixthInverse

/-! ### 1. Tail truncation balance `lam = c * η^3`, `H = 1 / lam` -/

theorem sixth_inverse_tail_balance (η c : ℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let lam : ℝ := c * η ^ 3
    let H : ℝ := 1 / lam
    0 < lam ∧ lam ≤ 1 ∧ 1 ≤ H ∧ lam * H = 1 := by
  dsimp only
  have hpow0 : 0 < η ^ 3 := pow_pos hη0 3
  have hpow1 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1
  have hlam0 : 0 < c * η ^ 3 := mul_pos hc0 hpow0
  have hlam1 : c * η ^ 3 ≤ 1 := by nlinarith
  have hne : c * η ^ 3 ≠ 0 := ne_of_gt hlam0
  refine ⟨hlam0, hlam1, (one_le_div hlam0).mpr hlam1, by field_simp [hne]⟩

/-! ### 2. Graph cleanup threshold `θ = δ^2 / 128` -/

theorem sixth_inverse_graph_cleanup (δ s : ℝ) (hδ : 0 < δ) :
    let θ : ℝ := δ ^ 2 / 128
    0 < θ ∧ δ ^ 2 * s ^ 2 - 64 * θ * s ^ 2 = δ ^ 2 * s ^ 2 / 2 := by
  dsimp only
  exact ⟨by positivity, by ring⟩

/-! ### 3. Overlap threshold positivity and `L = N^2 ≤ p` -/

theorem sixth_inverse_overlap_bound (ρ : ℝ) (hρ : 0 < ρ) (N p : ℕ) (hNp : N ^ 2 ≤ p) :
    0 < 2 / ρ ^ 2 ∧ (N ^ 2 : ℕ) ≤ p := by
  exact ⟨by positivity, hNp⟩

/-! ### 4. Subcritical exponent margin `0 < 1 - 2 * α` -/

theorem sixth_inverse_rearrangement_exp (α : ℝ) (hα : α < 1 / 2) :
    0 < 1 - 2 * α ∧ 2 * α < 1 := by
  exact ⟨by linarith, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleySixthInverse
