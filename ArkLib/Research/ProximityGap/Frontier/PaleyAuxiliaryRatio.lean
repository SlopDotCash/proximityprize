/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Four-cycle signs after introducing a fifth site (`paley-auxiliary-ratio.md`)

Standalone Mathlib-only formalization of the exponent thresholds, Holder five-site moment
algebra, convolution-matrix Frobenius identity, and full-line rank lower bound from
`docs/research/proximity-gap/paley-auxiliary-ratio.md`:

1. **`auxiliary_ratio_exponent_checks`:** verifies over `ℚ`:
   - `D_1` at `M = sqrt p` (`N = p^(1/4)`): `(1 / 2) - (1 / 2) * (1 / 2) - (1 / 4) = 0`,
   - `D_2` first term at `M = N` (`N = p^(1/4)`): `(1 / 2) - (8 / 5 + 2 / 5) * (1 / 4) = 0`,
   - `D_2` first term at `M = sqrt p` (`N = p^(3/16)`):
     `(1 / 2) - (2 / 5) * (1 / 2) - (8 / 5) * (3 / 16) = 0`,
   - Holder exponents: `(4 / 5 : ℚ) + 1 / 5 = 1`, `(4 / 5 : ℚ) * 6 = 24 / 5`,
     `(1 / 5 : ℚ) * 6 = 6 / 5`, `(24 / 5 : ℚ) - 8 = -2 * (8 / 5)`,
     `(6 / 5 : ℚ) - 2 = -2 * (2 / 5)`.
2. **`convolution_matrix_frob_sq`:** for any finite group `G` of order `q` (`0 < q`) and any
   ratio law `π : G → ℝ`, proves:
   `∑ u : G, ∑ v : G, (π (v * u⁻¹) / (q : ℝ)) ^ 2 = (∑ r : G, π r ^ 2) / (q : ℝ)`.
3. **`full_line_rank_lower_bound`:** for `Δ p r N : ℝ` with `0 < N`, `0 < p`, `0 ≤ r`,
   `4 ≤ N * Δ ^ 4`, and `Δ ^ 4 ≤ 2 / N + Real.sqrt (p * r) / (N * Real.sqrt p)`, proves:
   `N ^ 2 * Δ ^ 8 / 4 ≤ r`.
4. **`two_cycle_repeat_loss`:** for `N : ℕ` with `1 ≤ N`, putting `qN = (N : ℚ)`, proves
   `1 - ((qN - 1) / qN) ^ 2 ≤ 2 / qN`.

This file does NOT formalize the Cauchy-Schwarz four-cycle reduction, the quadratic shift
orthogonality bound `‖K‖_op ≤ sqrt p`, the fourth/fifth falling moment theorems, or the dyadic
block trimming argument producing the `log p` factor in `(2)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyAuxiliaryRatio

/-! ### 1. Exponent thresholds and Holder five-site algebra -/

theorem auxiliary_ratio_exponent_checks :
    (1 / 2 : ℚ) - (1 / 2) * (1 / 2) - 1 / 4 = 0 ∧
    (1 / 2 : ℚ) - (8 / 5 + 2 / 5) * (1 / 4) = 0 ∧
    (1 / 2 : ℚ) - (2 / 5) * (1 / 2) - (8 / 5) * (3 / 16) = 0 ∧
    (4 / 5 : ℚ) + 1 / 5 = 1 ∧
    (4 / 5 : ℚ) * 6 = 24 / 5 ∧
    (1 / 5 : ℚ) * 6 = 6 / 5 ∧
    (24 / 5 : ℚ) - 8 = -2 * (8 / 5) ∧
    (6 / 5 : ℚ) - 2 = -2 * (2 / 5) := by
  norm_num

/-! ### 2. Exact Frobenius norm of the ratio convolution matrix -/

theorem convolution_matrix_frob_sq {G : Type*} [Group G] [Fintype G]
    (π : G → ℝ) :
    let q : ℝ := (Fintype.card G : ℝ)
    ∑ u : G, ∑ v : G, (π (v * u⁻¹) / q) ^ 2 = (∑ r : G, π r ^ 2) / q := by
  dsimp only
  set q : ℝ := (Fintype.card G : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hinner : ∀ u : G, ∑ v : G, (π (v * u⁻¹) / q) ^ 2 = (∑ r : G, π r ^ 2) / q ^ 2 := by
    intro u
    have he : ∑ v : G, π (v * u⁻¹) ^ 2 = ∑ r : G, π r ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight u⁻¹) _ _ fun _ => rfl
    simp_rw [div_pow, ← Finset.sum_div, he]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change q * ((∑ r : G, π r ^ 2) / q ^ 2) = (∑ r : G, π r ^ 2) / q
  field_simp [hqpos.ne']

/-! ### 3. Full-line necessary rank bound -/

theorem full_line_rank_lower_bound (Δ p r N : ℝ)
    (hN : 0 < N) (hp : 0 < p) (hr : 0 ≤ r)
    (hdom : 4 ≤ N * Δ ^ 4)
    (hb : Δ ^ 4 ≤ 2 / N + Real.sqrt (p * r) / (N * Real.sqrt p)) :
    N ^ 2 * Δ ^ 8 / 4 ≤ r := by
  have hhalf : 2 / N ≤ Δ ^ 4 / 2 := by
    rw [div_le_div_iff₀ hN (by norm_num)]
    linarith
  have hsqrt : Δ ^ 4 / 2 ≤ Real.sqrt r / N := by
    have heq : Real.sqrt (p * r) / (N * Real.sqrt p) = Real.sqrt r / N := by
      rw [Real.sqrt_mul hp.le, mul_comm (Real.sqrt p) (Real.sqrt r),
        mul_div_mul_right _ _ (Real.sqrt_pos.mpr hp).ne']
    rw [heq] at hb
    linarith
  have hmul : N * Δ ^ 4 / 2 ≤ Real.sqrt r := by
    have := mul_le_mul_of_nonneg_left hsqrt hN.le
    have hsimp : N * (Real.sqrt r / N) = Real.sqrt r := by field_simp [hN.ne']
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hmul 2
  rw [Real.sq_sqrt hr] at hsq
  have hrew : (N * Δ ^ 4 / 2) ^ 2 = N ^ 2 * Δ ^ 8 / 4 := by ring
  linarith

/-! ### 4. Distinct-sampling repeat loss -/

theorem two_cycle_repeat_loss (N : ℕ) (hN : 1 ≤ N) :
    let qN : ℚ := (N : ℚ)
    1 - ((qN - 1) / qN) ^ 2 ≤ 2 / qN := by
  dsimp only
  have hpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have heq : 1 - (((N : ℚ) - 1) / (N : ℚ)) ^ 2 = 2 / (N : ℚ) - 1 / (N : ℚ) ^ 2 := by
    field_simp [hpos.ne']; ring
  rw [heq]
  have : 0 ≤ 1 / (N : ℚ) ^ 2 := by positivity
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyAuxiliaryRatio
