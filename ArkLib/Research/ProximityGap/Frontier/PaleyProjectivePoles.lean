/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exceptional poles for projective differences (`paley-projective-poles.md`)

Standalone Mathlib-only formalization of the cross-ratio invariance of `x ↦ (x - t)⁻¹`, the
diagonal-overlap discard bound `ρ^2 * M^2 * L / 2 ≤ ρ^2 * M^2 * L - M * L`, the product-set
covering ratio check, and the exponent identities from
`docs/research/proximity-gap/paley-projective-poles.md`:

1. **`proj_poles_cross_ratio_inv`:** over any field `K`, for `a b a' b' t : K` with `a ≠ t`,
   `b ≠ t`, `a' ≠ t`, `b' ≠ t`, `b ≠ a'`, `b' ≠ a`, setting `f x = (x - t)⁻¹`, proves
   `((f b - f a) * (f b' - f a')) / ((f b - f a') * (f b' - f a)) =`
   `((b - a) * (b' - a')) / ((b - a') * (b' - a))`.
2. **`proj_poles_overlap_discard`:** for `ρ M L : ℝ` with `0 < ρ`, `0 < L`, and
   `2 / ρ ^ 2 ≤ M`, proves `ρ ^ 2 * M ^ 2 * L / 2 ≤ ρ ^ 2 * M ^ 2 * L - M * L`.
3. **`proj_poles_disjoint_product_bound`:** for `a b c N : ℕ` with `0 < b`, `a * b ≤ c`, and
   `2 ≤ N`, proves `a ≤ c / b` and `2 * N ^ 3 + N ^ 4 ≤ 3 * N ^ 4`.
4. **`proj_poles_exponent_check`:** for `σ : ℝ`, proves
   `3 * (1 / 2 - σ) - 1 = 1 / 2 - 3 * σ` and `(1 / 3 : ℝ) < 1`.

This file does NOT formalize the inverse sixth-moment estimate, Plunnecke-Ruzsa, the triple
collision dispersion bound, or the double-pole estimate.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyProjectivePoles

/-! ### 1. Cross-ratio invariance under inversion `x ↦ (x - t)⁻¹` -/

theorem proj_poles_cross_ratio_inv {K : Type*} [Field K]
    (a b a' b' t : K)
    (hat : a ≠ t) (hbt : b ≠ t) (ha't : a' ≠ t) (hb't : b' ≠ t)
    (hba' : b ≠ a') (hb'a : b' ≠ a) :
    let f (x : K) : K := (x - t)⁻¹
    ((f b - f a) * (f b' - f a')) / ((f b - f a') * (f b' - f a)) =
      ((b - a) * (b' - a')) / ((b - a') * (b' - a)) := by
  dsimp only
  have h1 : a - t ≠ 0 := sub_ne_zero.mpr hat
  have h2 : b - t ≠ 0 := sub_ne_zero.mpr hbt
  have h3 : a' - t ≠ 0 := sub_ne_zero.mpr ha't
  have h4 : b' - t ≠ 0 := sub_ne_zero.mpr hb't
  have h5 : b - a' ≠ 0 := sub_ne_zero.mpr hba'
  have h6 : b' - a ≠ 0 := sub_ne_zero.mpr hb'a
  have hdiff : ∀ x y : K, x - t ≠ 0 → y - t ≠ 0 →
      (x - t)⁻¹ - (y - t)⁻¹ = (y - x) / ((x - t) * (y - t)) := by
    intro x y hx hy; field_simp [hx, hy]; ring
  rw [hdiff b a h2 h1, hdiff b' a' h4 h3, hdiff b a' h2 h3, hdiff b' a h4 h1]
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

/-! ### 2. Discarding diagonal overlaps when `M ≥ 2 / ρ^2` -/

theorem proj_poles_overlap_discard (ρ M L : ℝ)
    (hρ : 0 < ρ) (hL : 0 < L) (hM : 2 / ρ ^ 2 ≤ M) :
    ρ ^ 2 * M ^ 2 * L / 2 ≤ ρ ^ 2 * M ^ 2 * L - M * L := by
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have h2 : 2 ≤ M * ρ ^ 2 := (div_le_iff₀ hρ2).mp hM
  have hM0 : 0 ≤ M := by nlinarith
  have hML : M * L ≤ ρ ^ 2 * M ^ 2 * L / 2 := by nlinarith [mul_nonneg hM0 hL.le]
  linarith

/-! ### 3. Disjoint covering ratio and four-cycle degeneracy bound -/

theorem proj_poles_disjoint_product_bound (a b c N : ℕ)
    (hb : 0 < b) (hab : a * b ≤ c) (hN : 2 ≤ N) :
    a ≤ c / b ∧ 2 * N ^ 3 + N ^ 4 ≤ 3 * N ^ 4 := by
  refine ⟨(Nat.le_div_iff_mul_le hb).mpr hab, ?_⟩
  have hN3 : 0 ≤ N ^ 3 := Nat.zero_le _
  have hle : N ^ 3 ≤ N ^ 4 := by
    calc N ^ 3 = N ^ 3 * 1 := by ring
      _ ≤ N ^ 3 * N := Nat.mul_le_mul_left _ (by omega)
      _ = N ^ 4 := by ring
  omega

/-! ### 4. Exponent identity for `N^3 / p` at `N = p^(1/2 - σ)` -/

theorem proj_poles_exponent_check (σ : ℝ) :
    3 * (1 / 2 - σ) - 1 = 1 / 2 - 3 * σ ∧ (1 / 3 : ℝ) < 1 := by
  exact ⟨by ring, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyProjectivePoles
