/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Every two-locator ratio comparison on the 32nd roots lifts (`mu32-odd-ratio-norm.md`)

Standalone Mathlib-only formalization of the sorting-ratio monotonicity step, the product-of-
squares binomial expansion behind the `3^8` term bound, and the quoted certified norm ceiling from
`docs/research/proximity-gap/mu32-odd-ratio-norm.md`:

1. **`ratio_append_weakly_increases`:** for `num den a b : ℝ` with `0 < num`, `0 < den`, `0 < b`,
   and `b ≤ a`, proves `num / den ≤ (num * a) / (den * b)`. (Justifies replacing any smaller pair
   of numerator/denominator factors by the next largest/smallest pair up to size `15`.)
2. **`ratio_chain_mono`:** extends `ratio_append_weakly_increases` to any `S ⊆ T : Finset (Fin m)`
   when `0 < lo i ≤ hi i`.
3. **`prod_one_add_sq_bound`:** for any finite index set `S` and `r u : ι → ℝ` with `0 ≤ r j` and
   `r j ≤ u j`, proves `∏ j ∈ S, (1 + r j) ^ 2 ≤ ∏ j ∈ S, (1 + u j) ^ 2`.
4. **`single_binomial_term_identity`:** for `x : ℝ`, verifies `(1 + x) ^ 2 = 1 + 2 * x + x ^ 2`
   (giving the coefficient `2 ^ #{j | k_j = 1}` when expanding `∏_{j=1}^8 (1 + r_j)^2`).
5. **`mu32_odd_ratio_certified_ceiling`:** verifies the quoted certified upper bound and shift
   hierarchy:
   - `1059817979418695800597244705707477435417014081 < 2 ^ 150`,
   - `2 ^ 131 < 2 ^ 132 ∧ 2 ^ 132 < 2 ^ 133 ∧ 2 ^ 133 < 2 ^ 142 ∧ 2 ^ 142 < 2 ^ 150`,
   - `3 ^ 8 = 6561` and `15 + 15 = 30`.

This file does NOT formalize the Galois-orbit reduction over `Q(zeta_32)`, the valuation
cancellation at `1 - zeta`, the directed-rounding cosine/chord computation producing the quoted
literal `1059817979418695800597244705707477435417014081`, or
`scripts/probes/probe_mu32_odd_ratio_norm.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu32OddRatioNorm

/-! ### 1. Ratio monotonicity when appending a `>= 1` factor pair -/

theorem ratio_append_weakly_increases (num den a b : ℝ)
    (hnum : 0 < num) (hden : 0 < den) (hb : 0 < b) (hba : b ≤ a) :
    num / den ≤ (num * a) / (den * b) := by
  rw [div_le_div_iff₀ hden (mul_pos hden hb)]
  have h1 : num * b ≤ num * a := mul_le_mul_of_nonneg_left hba hnum.le
  have h2 := mul_le_mul_of_nonneg_left h1 hden.le
  linarith

theorem ratio_chain_mono {m : ℕ} (hi lo : Fin m → ℝ)
    (hlo_pos : ∀ i, 0 < lo i) (horder : ∀ i, lo i ≤ hi i) (S T : Finset (Fin m)) (hST : S ⊆ T) :
    (∏ i ∈ S, hi i) / (∏ i ∈ S, lo i) ≤ (∏ i ∈ T, hi i) / (∏ i ∈ T, lo i) := by
  have hhi_pos : ∀ i, 0 < hi i := fun i => lt_of_lt_of_le (hlo_pos i) (horder i)
  have h1 : ∏ i ∈ T, hi i = (∏ i ∈ S, hi i) * (∏ i ∈ T \ S, hi i) := by
    rw [mul_comm, Finset.prod_sdiff hST]
  have h2 : ∏ i ∈ T, lo i = (∏ i ∈ S, lo i) * (∏ i ∈ T \ S, lo i) := by
    rw [mul_comm, Finset.prod_sdiff hST]
  rw [h1, h2]
  have hpr : ∏ i ∈ T \ S, lo i ≤ ∏ i ∈ T \ S, hi i := by
    gcongr with i _
    · exact fun j _ => (hlo_pos j).le
    · exact horder i
  exact ratio_append_weakly_increases _ _ _ _
    (Finset.prod_pos fun i _ => hhi_pos i)
    (Finset.prod_pos fun i _ => hlo_pos i)
    (Finset.prod_pos fun i _ => hlo_pos i)
    hpr

/-! ### 2. Monotonicity and binomial expansion of `∏ (1 + r_j)^2` -/

theorem prod_one_add_sq_bound {ι : Type*} (S : Finset ι) (r u : ι → ℝ)
    (hr : ∀ j ∈ S, 0 ≤ r j) (hru : ∀ j ∈ S, r j ≤ u j) :
    ∏ j ∈ S, (1 + r j) ^ 2 ≤ ∏ j ∈ S, (1 + u j) ^ 2 := by
  gcongr with j hj
  · linarith [hr j hj]
  · linarith [hru j hj]

theorem single_binomial_term_identity (x : ℝ) :
    (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by
  ring

/-! ### 3. Quoted certified norm ceiling and shift hierarchy -/

theorem mu32_odd_ratio_certified_ceiling :
    1059817979418695800597244705707477435417014081 < 2 ^ 150 ∧
    2 ^ 131 < 2 ^ 132 ∧ 2 ^ 132 < 2 ^ 133 ∧ 2 ^ 133 < 2 ^ 142 ∧ 2 ^ 142 < 2 ^ 150 ∧
    3 ^ 8 = 6561 ∧ 15 + 15 = 30 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Mu32OddRatioNorm
