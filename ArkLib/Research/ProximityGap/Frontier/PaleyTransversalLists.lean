/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Lists on a prescribed transversal (`paley-transversal-lists.md`)

Standalone Mathlib-only formalization of the quadratic interval injectivity (`q_i = 2*n*i^2 + i`
gives disjoint sum intervals `I_i + I_j` for distinct unordered pairs), the exponent window
checks (`14 * β + 4 * δ < ε`, `2 * δ < β * τ`), the `512`-normalized row-mean lower/upper bounds
(`3 / 16` and `-1 / 32`), and the Hoeffding mean threshold `n * ρ / 16` from
`docs/research/proximity-gap/paley-transversal-lists.md`:

1. **`quadratic_interval_sum_injective`:** for `n i j i' j' : ℕ` with `i < n`, `j < n`,
   `i' < n`, `j' < n`, setting `q k := 2 * n * k ^ 2 + k`:
   - `q i < 2 * n ^ 3`,
   - `q i + q j = q i' + q j' → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')`.
2. **`transversal_param_windows`:** for `ε β τ δ : ℝ` with
   `δ < min (β * τ / 2) ((ε - 14 * β) / 4)`:
   proves `14 * β + 4 * δ < ε` and `2 * δ < β * τ`.
3. **`cleaned_interval_mean_bounds`:** for `ρ : ℝ` with `0 < ρ` and `ρ ≤ 1`:
   - `3 * ρ / 16 ≤ (ρ / 4 - 2 * ρ / 512) / (1 + ρ / 512)`,
   - `-ρ / 32 ≤ (-2 * ρ / 512) / (1 - 2 * ρ / 512)`.
4. **`hoeffding_row_mean_check`:** for `n : ℕ` and `ρ : ℝ` with `0 < ρ` and
   `7 * ρ / 64 + 1 ≤ (n : ℝ) * ρ / 64`, proves
   `(n : ℝ) * ρ / 16 ≤ ((n / 2 : ℕ) : ℝ) * (3 * ρ / 16) - (((n + 1) / 2 : ℕ) : ℝ) * (ρ / 32) - 1`.

This file does NOT formalize the additive Fourier indicator expansion, the two-point character
bound, Markov's inequality, Hoeffding's inequality, or the subset-sampling equivalence.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTransversalLists

/-! ### 1. Disjointness of sum intervals via `q_i = 2 * n * i^2 + i` -/

theorem quadratic_interval_sum_injective (n i j i' j' : ℕ)
    (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n) :
    let q : ℕ → ℕ := fun k => 2 * n * k ^ 2 + k
    q i < 2 * n ^ 3 ∧
    (q i + q j = q i' + q j' → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have h1 : i ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 2 * n * (n - 1) ^ 2 + (n - 1) < 2 * n ^ 3 := by
      have hn : 1 ≤ n := by omega
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hz : (2 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) ^ 2 + ((n - 1 : ℕ) : ℤ)) < 2 * (n : ℤ) ^ 3 := by
        rw [hcast]
        have hnz : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        nlinarith
      exact_mod_cast hz
    have h3 : 2 * n * i ^ 2 + i ≤ 2 * n * (n - 1) ^ 2 + (n - 1) := by
      have hmul : 2 * n * i ^ 2 ≤ 2 * n * (n - 1) ^ 2 := Nat.mul_le_mul_left (2 * n) h1
      omega
    omega
  · intro heq
    have hmod1 : (2 * n * i ^ 2 + i + (2 * n * j ^ 2 + j)) % (2 * n) = i + j := by
      rw [show 2 * n * i ^ 2 + i + (2 * n * j ^ 2 + j) = (i + j) + (2 * n) * (i ^ 2 + j ^ 2) by
        ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (2 * n * i' ^ 2 + i' + (2 * n * j' ^ 2 + j')) % (2 * n) = i' + j' := by
      rw [show 2 * n * i' ^ 2 + i' + (2 * n * j' ^ 2 + j') =
          (i' + j') + (2 * n) * (i' ^ 2 + j' ^ 2) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hsum : i + j = i' + j' := by rw [← hmod1, heq, hmod2]
    have hsq_mul : 2 * n * (i ^ 2 + j ^ 2) = 2 * n * (i' ^ 2 + j' ^ 2) := by linarith
    have hsq : i ^ 2 + j ^ 2 = i' ^ 2 + j' ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (by omega) hsq_mul
    have hprod : ((i : ℤ) - (i' : ℤ)) * ((i : ℤ) - (j' : ℤ)) = 0 := by
      have hs : (i : ℤ) + j = i' + j' := by exact_mod_cast hsum
      have hq : (i : ℤ) ^ 2 + j ^ 2 = i' ^ 2 + j' ^ 2 := by exact_mod_cast hsq
      nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · left; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega⟩

/-! ### 2. Parameter window inequalities -/

theorem transversal_param_windows (ε β τ δ : ℝ)
    (hδ1 : δ < min (β * τ / 2) ((ε - 14 * β) / 4)) :
    14 * β + 4 * δ < ε ∧ 2 * δ < β * τ := by
  have h1 : δ < β * τ / 2 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have h2 : δ < (ε - 14 * β) / 4 := lt_of_lt_of_le hδ1 (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Cleaned-interval row-mean bounds -/

theorem cleaned_interval_mean_bounds (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    3 * ρ / 16 ≤ (ρ / 4 - 2 * ρ / 512) / (1 + ρ / 512) ∧
    -ρ / 32 ≤ (-2 * ρ / 512) / (1 - 2 * ρ / 512) := by
  constructor
  · rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ρ / 512)]
    nlinarith
  · rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * ρ / 512)]
    nlinarith

/-! ### 4. Conditional row-mean lower bound before Hoeffding -/

theorem hoeffding_row_mean_check (n : ℕ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hlarge : 7 * ρ / 64 + 1 ≤ (n : ℝ) * ρ / 64) :
    (n : ℝ) * ρ / 16 ≤
      ((n / 2 : ℕ) : ℝ) * (3 * ρ / 16) - (((n + 1) / 2 : ℕ) : ℝ) * (ρ / 32) - 1 := by
  have h1 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have hq : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    exact_mod_cast this
  nlinarith

end ArkLib.Research.ProximityGap.Frontier.PaleyTransversalLists
