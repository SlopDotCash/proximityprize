/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A single character can dominate the whole product excess (`paley-lone-character.md`)

Standalone Mathlib-only formalization of the second-moment formula, Bernoulli-sampling probability
bounds, and `2r`-th moment dominance inequality from
`docs/research/proximity-gap/paley-lone-character.md`:

1. **`lone_character_moment_dominance`:** for any finite set `S` of excluded characters with
   `S.card ≤ p`, magnitudes `F : ι → ℝ` with `0 ≤ F i ≤ B` on `S`, dominant magnitude `Fchi : ℝ`
   with `0 < Fchi`, and `r : ℕ`, proves:
   `(∑ i ∈ S, F i ^ (2 * r)) / Fchi ^ (2 * r) ≤ (p : ℝ) * (B / Fchi) ^ (2 * r)`.
2. **`lone_character_ratio_sq`:** for `c1 ≠ 0`, `0 < N`, `0 < logp`, putting
   `B = c2 * √logp / N` and `Fchi = c1 / √(N * logp)`, proves:
   `(B / Fchi) ^ 2 = (c2 / c1) ^ 2 * logp ^ 2 / N`.
3. **`bernoulli_prob_in_unit_interval`:** for `N p U L : ℝ` with `0 ≤ N`, `2 * N ≤ p`, `0 < p`,
   `0 < L`, and `|U| ≤ L`, proves:
   `0 ≤ (N / p) * (1 + U / (2 * L)) ∧ (N / p) * (1 + U / (2 * L)) ≤ 1`.
4. **`diagonal_offdiag_second_moment`:** for `N p : ℝ` with `p ≠ 0`, proves the exact
   second-moment algebraic identity `(N * (p - 1) - N * (N - 1)) / p = N - N ^ 2 / p`.
5. **`lone_character_exponent_check`:** for `β : ℝ`, `r : ℕ` with `1 < (r : ℝ) * β`, proves
   `1 - (r : ℝ) * β < 0`.

This file does NOT formalize Azuma's inequality, the multiplicative Weil bound `|∑ ψ(t)φ̄(t-1)| ≤
√p`, Bernstein's concentration bound, Chebyshev's inequality, or the construction of `A, B`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyLoneCharacter

/-! ### 1. `2r`-th moment dominance of a single character -/

theorem lone_character_moment_dominance {ι : Type*} (S : Finset ι) (p r : ℕ)
    (F : ι → ℝ) (B Fchi : ℝ)
    (hcard : S.card ≤ p) (hF0 : ∀ i ∈ S, 0 ≤ F i) (hFB : ∀ i ∈ S, F i ≤ B)
    (hFchi : 0 < Fchi) :
    (∑ i ∈ S, F i ^ (2 * r)) / Fchi ^ (2 * r) ≤ (p : ℝ) * (B / Fchi) ^ (2 * r) := by
  by_cases he : S = ∅
  · subst he
    simp only [Finset.sum_empty, zero_div]
    exact mul_nonneg (Nat.cast_nonneg p) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r)
  · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hB_nn : 0 ≤ B := (hF0 i0 hi0).trans (hFB i0 hi0)
    have hsum : ∑ i ∈ S, F i ^ (2 * r) ≤ (p : ℝ) * B ^ (2 * r) := by
      calc ∑ i ∈ S, F i ^ (2 * r)
          ≤ ∑ _i ∈ S, B ^ (2 * r) :=
              Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hF0 i hi) (hFB i hi) (2 * r)
        _ = (S.card : ℝ) * B ^ (2 * r) := by simp
        _ ≤ (p : ℝ) * B ^ (2 * r) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB_nn _)
              exact_mod_cast hcard
    have hdiv := div_le_div_of_nonneg_right hsum (pow_pos hFchi (2 * r)).le
    rwa [mul_div_assoc, ← div_pow] at hdiv

theorem lone_character_ratio_sq (c1 c2 N logp : ℝ)
    (hc1 : c1 ≠ 0) (hN : 0 < N) (hlogp : 0 < logp) :
    let B : ℝ := c2 * Real.sqrt logp / N
    let Fchi : ℝ := c1 / Real.sqrt (N * logp)
    (B / Fchi) ^ 2 = (c2 / c1) ^ 2 * logp ^ 2 / N := by
  dsimp only
  have hsq1 : (Real.sqrt logp) ^ 2 = logp := Real.sq_sqrt hlogp.le
  have hsq2 : (Real.sqrt (N * logp)) ^ 2 = N * logp := Real.sq_sqrt (mul_nonneg hN.le hlogp.le)
  have hrt_ne : Real.sqrt (N * logp) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hN hlogp)).ne'
  rw [div_pow, div_pow, div_pow, mul_pow, hsq1, hsq2]
  field_simp [hc1, hN.ne', hlogp.ne', hrt_ne]

/-! ### 2. Bernoulli selection probability in `[0, 1]` -/

theorem bernoulli_prob_in_unit_interval (N p U L : ℝ)
    (hN : 0 ≤ N) (h2Np : 2 * N ≤ p) (hp : 0 < p) (hL : 0 < L) (hU : |U| ≤ L) :
    let lam : ℝ := (N / p) * (1 + U / (2 * L))
    0 ≤ lam ∧ lam ≤ 1 := by
  dsimp only
  have hUlo : -L ≤ U := (abs_le.mp hU).1
  have hUhi : U ≤ L := (abs_le.mp hU).2
  have hfac_lo : 1 / 2 ≤ 1 + U / (2 * L) := by
    have : -(1 / 2 : ℝ) ≤ U / (2 * L) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hfac_hi : 1 + U / (2 * L) ≤ 3 / 2 := by
    have : U / (2 * L) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  constructor
  · exact mul_nonneg (div_nonneg hN hp.le) (by linarith)
  · have hNp : N / p ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
    have hmul := mul_le_mul hNp hfac_hi (by linarith) (by norm_num)
    linarith

/-! ### 3. Diagonal + off-diagonal second-moment identity -/

theorem diagonal_offdiag_second_moment (N p : ℝ) (hp : p ≠ 0) :
    (N * (p - 1) - N * (N - 1)) / p = N - N ^ 2 / p := by
  field_simp [hp]
  ring

/-! ### 4. Relative error exponent check -/

theorem lone_character_exponent_check (β : ℝ) (r : ℕ) (h : 1 < (r : ℝ) * β) :
    1 - (r : ℝ) * β < 0 := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyLoneCharacter
