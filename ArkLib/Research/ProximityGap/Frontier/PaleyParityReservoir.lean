/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A lone parity obstruction under simultaneous product amplification
(`paley-parity-reservoir.md`)

Standalone Mathlib-only formalization of the parameter window inequalities, the sign-matching
product indicator check, the inclusion-exclusion partition exponent bound, and the collision-error
exponent check from `docs/research/proximity-gap/paley-parity-reservoir.md`:

1. **`reservoir_param_windows`:** for `γ β τ η : ℝ` with `0 < τ < min (1 / 2 - γ) β` and
   `0 < η < min (1 / 2 - γ - τ) ((β - τ) / 2)`, proves `0 < 1 / 2 - γ - τ`,
   `0 < (β - τ) / 2`, `2 * η < β`, `2 * η < β - τ`, and `η < 1 / 2 - γ`.
2. **`partition_block_exponent`:** for `r b s : ℕ` with `s ≤ b`, `b ≤ r`, and
   `s + 2 * (b - s) ≤ r` (every non-singleton block has size at least `2`), proves
   `r - s ≤ 2 * (r - b)` and, for `β η : ℝ` with `0 ≤ η` and `2 * η ≤ β`,
   `(r : ℝ) * η ≤ ((r - b : ℕ) : ℝ) * β + (s : ℝ) * η`.
3. **`sign_indicator_match_eval`:** for `k : ℕ`, `σ τ : Fin k → ℤ` with
   `∀ i, σ i = 1 ∨ σ i = -1` and `∀ i, τ i = 1 ∨ τ i = -1`, proves:
   - if `∀ i, τ i = σ i`, then `∏ i : Fin k, (1 + σ i * τ i) = 2 ^ k`,
   - if `∃ i, τ i ≠ σ i`, then `∏ i : Fin k, (1 + σ i * τ i) = 0`.
4. **`collision_error_exponent_neg`:** for `r : ℕ` and `η : ℝ`, if `1 < (r : ℝ) * η`, proves
   `2 - 2 * (r : ℝ) * η < 0`.

This file does NOT formalize the multiplicative Weil estimate, Azuma's inequality without
replacement, finite abelian group character extension, or Fourier inversion on the coset `C`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyParityReservoir

/-! ### 1. Admissible parameter windows -/

theorem reservoir_param_windows (γ β τ η : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < min (1 / 2 - γ) β)
    (hη0 : 0 < η) (hη1 : η < min (1 / 2 - γ - τ) ((β - τ) / 2)) :
    0 < 1 / 2 - γ - τ ∧
    0 < (β - τ) / 2 ∧
    2 * η < β ∧
    2 * η < β - τ ∧
    η < 1 / 2 - γ := by
  have hτ_g : τ < 1 / 2 - γ := lt_of_lt_of_le hτ1 (min_le_left _ _)
  have hτ_b : τ < β := lt_of_lt_of_le hτ1 (min_le_right _ _)
  have hη_g : η < 1 / 2 - γ - τ := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη_b : η < (β - τ) / 2 := lt_of_lt_of_le hη1 (min_le_right _ _)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Inclusion-exclusion partition exponent bound -/

theorem partition_block_exponent (r b s : ℕ) (β η : ℝ)
    (hsb : s ≤ b) (hbr : b ≤ r) (hns : s + 2 * (b - s) ≤ r)
    (hη0 : 0 ≤ η) (hβη : 2 * η ≤ β) :
    r - s ≤ 2 * (r - b) ∧
    (r : ℝ) * η ≤ ((r - b : ℕ) : ℝ) * β + (s : ℝ) * η := by
  have hnat : r - s ≤ 2 * (r - b) := by omega
  refine ⟨hnat, ?_⟩
  have hcast : (r : ℝ) - (s : ℝ) ≤ 2 * ((r - b : ℕ) : ℝ) := by
    have hsr : s ≤ r := le_trans hsb hbr
    have : ((r - s : ℕ) : ℝ) ≤ ((2 * (r - b) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sub hsr] using this
  nlinarith

/-! ### 3. Sign-matching product indicator -/

theorem sign_indicator_match_eval (k : ℕ) (σ τ : Fin k → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ i, τ i = 1 ∨ τ i = -1) :
    ((∀ i, τ i = σ i) → (∏ i : Fin k, (1 + σ i * τ i)) = 2 ^ k) ∧
    ((∃ i, τ i ≠ σ i) → (∏ i : Fin k, (1 + σ i * τ i)) = 0) := by
  constructor
  · intro heq
    have hterm : ∀ i : Fin k, 1 + σ i * τ i = 2 := by
      intro i
      rw [heq i]
      rcases hσ i with h | h <;> simp [h]
    simp [hterm]
  · rintro ⟨i, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hσ i with h1 | h1 <;> rcases hτ i with h2 | h2
    · exact absurd (by rw [h1, h2]) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (by rw [h1, h2]) hne

/-! ### 4. Collision-error decay exponent -/

theorem collision_error_exponent_neg (r : ℕ) (η : ℝ) (h : 1 < (r : ℝ) * η) :
    2 - 2 * (r : ℝ) * η < 0 := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyParityReservoir
