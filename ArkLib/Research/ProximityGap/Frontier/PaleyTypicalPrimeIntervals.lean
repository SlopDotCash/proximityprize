/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Paley operator norms on one progression (`paley-typical-prime-intervals.md`)

Standalone Mathlib-only formalization of the ternary labeled-row Hamming-ball list bound, the
four-site normalization error bound, and the exponent parameter checks from
`docs/research/proximity-gap/paley-typical-prime-intervals.md`:

1. **`labeled_row_hamming_ball_bound`:** for `u m : ℕ` (`0 < u`), `t Λ : ℝ` (`1 < t * u`,
   `0 ≤ Λ`), a binary word `w : Fin u → ℝ`, a ternary matrix `M : Fin m → Fin u → ℝ` satisfying
   the operator-norm inequality `∑ i : Fin m, (∑ j : Fin u, M i j * w j) ^ 2 ≤ Λ ^ 2 * u`, and a
   subset `L : Finset (Fin m)` whose rows each satisfy `t * u - 1 ≤ ∑ j : Fin u, M i j * w j`,
   proves `(L.card : ℝ) ≤ Λ ^ 2 * (u : ℝ) / (t * (u : ℝ) - 1) ^ 2`.
2. **`hamming_to_ternary_correlation`:** if `b w : Fin u → ℝ` take values in `{-1, 1}`,
   `dH = (Finset.univ.filter (fun j => b j ≠ w j)).card`, `2 * dH ≤ (1 - t) * u`, and
   `r : Fin u → ℝ` agrees with `b` on all coordinates except at most one site where `r j = 0`,
   proves `t * u - 1 ≤ ∑ j : Fin u, r j * w j`.
3. **`four_site_normalization_bound`:** over `ℚ`, for `4 ≤ n`,
   `E = n * (n - 1) * (2 * n - 3) + 8 * (4 * N - n * (n - 1) * (n - 2) * (n - 3) / 24)`,
   `n * (n - 1) ^ 2 ≤ E`, and `E ≤ Λ ^ 2 * n * (n - 1)`, proves
   `-(3 / (4 * (n - 3))) ≤ N / C4 - 1 / 4` and
   `N / C4 - 1 / 4 ≤ 3 * Λ ^ 2 / (4 * (n - 2) * (n - 3))`.
4. **`typical_prime_exponent_checks`:** verifies the exact exponent inequalities for the
   `P^{1/2+η}` (`r = 1 + ⌈1/(2ε)⌉`, `δ = η / (2r + 2)`, `ξ = δ / 3`) and `P^{1/4+η}`
   (`κ = min (η/4) (1/16)`, `β = 1/4 + κ`, `r = 1 + ⌈(1-β)/ε⌉`, `δ ≤ η / (8r)`, `ξ = η / 8`)
   parameter choices.

This file does NOT formalize Heath-Brown's quadratic large sieve, the mixed Burgess bound, the
divisor bound `d_r(m) ≪ m^ν`, or the Fourier diagonalization of the `2D x 2D` circulant matrix.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTypicalPrimeIntervals

/-! ### 1. Labeled-row Hamming-ball list bound -/

theorem labeled_row_hamming_ball_bound {m u : ℕ}
    (t Λ : ℝ) (ht : 1 < t * (u : ℝ))
    (w : Fin u → ℝ) (M : Fin m → Fin u → ℝ)
    (hop : ∑ i : Fin m, (∑ j : Fin u, M i j * w j) ^ 2 ≤ Λ ^ 2 * (u : ℝ))
    (L : Finset (Fin m))
    (hL : ∀ i ∈ L, t * (u : ℝ) - 1 ≤ ∑ j : Fin u, M i j * w j) :
    (L.card : ℝ) ≤ Λ ^ 2 * (u : ℝ) / (t * (u : ℝ) - 1) ^ 2 := by
  have hpos : 0 < t * (u : ℝ) - 1 := by linarith
  have hsum_lb : (L.card : ℝ) * (t * (u : ℝ) - 1) ^ 2 ≤
      ∑ i ∈ L, (∑ j : Fin u, M i j * w j) ^ 2 := by
    have : (L.card : ℝ) * (t * (u : ℝ) - 1) ^ 2 = ∑ _i ∈ L, (t * (u : ℝ) - 1) ^ 2 := by simp
    rw [this]
    exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hpos.le (hL i hi) 2
  have hsub : ∑ i ∈ L, (∑ j : Fin u, M i j * w j) ^ 2 ≤
      ∑ i : Fin m, (∑ j : Fin u, M i j * w j) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  exact (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (hsum_lb.trans (hsub.trans hop))

/-! ### 2. Hamming distance to ternary correlation -/

theorem hamming_to_ternary_correlation {u : ℕ} (t : ℝ)
    (b w r : Fin u → ℝ)
    (hb : ∀ j, b j = 1 ∨ b j = -1) (hw : ∀ j, w j = 1 ∨ w j = -1)
    (hdH : 2 * ((Finset.univ.filter fun j : Fin u => b j ≠ w j).card : ℝ) ≤ (1 - t) * (u : ℝ))
    (hzero : ∃ s : Finset (Fin u), s.card ≤ 1 ∧
      (∀ j ∈ s, r j = 0) ∧ (∀ j ∉ s, r j = b j)) :
    t * (u : ℝ) - 1 ≤ ∑ j : Fin u, r j * w j := by
  classical
  have hterm : ∀ j : Fin u, b j * w j = 1 - 2 * (if b j ≠ w j then (1 : ℝ) else 0) := by
    intro j
    rcases hb j with h1 | h1 <;> rcases hw j with h2 | h2 <;> simp [h1, h2] <;> norm_num
  have hbin : t * (u : ℝ) ≤ ∑ j : Fin u, b j * w j := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ _j : Fin u, (1 : ℝ)) = (u : ℝ) := by simp
    have h2 : ∑ j : Fin u, (if b j ≠ w j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin u => b j ≠ w j).card : ℝ) := by
      simp [Finset.sum_ite]
    rw [h1, h2]
    linarith
  rcases hzero with ⟨s, hscard, hrz, hreq⟩
  have hdrop : (∑ j : Fin u, b j * w j) - (∑ j : Fin u, r j * w j) ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : Fin u, (b j * w j - r j * w j)
        = ∑ j ∈ s, b j * w j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ s)]
            have h1 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ s),
                (b j * w j - r j * w j) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                rw [hreq j (Finset.mem_filter.mp hj).2, sub_self]
            rw [h1, add_zero]
            refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
            rw [hrz j hj, zero_mul, sub_zero]
      _ ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rcases hb j with h1 | h1 <;> rcases hw j with h2 | h2 <;> simp [h1, h2]
      _ = (s.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hscard
  linarith

/-! ### 3. Four-site normalization bound -/

theorem four_site_normalization_bound (n Λ E N : ℚ) (hn : 4 ≤ n)
    (hE : E = n * (n - 1) * (2 * n - 3) + 8 * (4 * N - n * (n - 1) * (n - 2) * (n - 3) / 24))
    (hlo : n * (n - 1) ^ 2 ≤ E) (hhi : E ≤ Λ ^ 2 * n * (n - 1)) :
    let C4 := n * (n - 1) * (n - 2) * (n - 3) / 24;
    -(3 / (4 * (n - 3))) ≤ N / C4 - 1 / 4 ∧
    N / C4 - 1 / 4 ≤ 3 * Λ ^ 2 / (4 * (n - 2) * (n - 3)) := by
  dsimp only
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hn3 : 0 < n - 3 := by linarith
  have hC4 : 0 < n * (n - 1) * (n - 2) * (n - 3) / 24 := by positivity
  constructor
  · have hdiff : -(n * (n - 1) * (n - 2)) ≤
        8 * (4 * N - n * (n - 1) * (n - 2) * (n - 3) / 24) := by nlinarith
    rw [← neg_div, div_sub_div _ _ hC4.ne' (by norm_num),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hdiff : 8 * (4 * N - n * (n - 1) * (n - 2) * (n - 3) / 24) ≤
        n * (n - 1) * Λ ^ 2 := by nlinarith
    rw [div_sub_div _ _ hC4.ne' (by norm_num),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### 4. Exponent checks for `P^{1/2+η}` and `P^{1/4+η}` regimes -/

theorem typical_prime_exponent_checks (η δ : ℝ) (r : ℕ)
    (hη : 0 < η) (hr : 1 ≤ (r : ℝ)) :
    let δ1 := η / (2 * (r : ℝ) + 2)
    let ξ1 := δ1 / 3
    let κ := min (η / 4) (1 / 16)
    let β := 1 / 4 + κ
    let ξ2 := η / 8
    1 / 2 + (2 * (r : ℝ) + 1) * δ1 + ξ1 < 1 / 2 + η ∧
    (δ ≤ η / (8 * (r : ℝ)) → β + 2 * (r : ℝ) * δ + ξ2 ≤ 1 / 4 + η) := by
  dsimp only
  constructor
  · have hden : 0 < 2 * (r : ℝ) + 2 := by linarith
    have h1 : (2 * (r : ℝ) + 1) * (η / (2 * (r : ℝ) + 2)) +
        (η / (2 * (r : ℝ) + 2)) / 3 < η := by
      rw [show (2 * (r : ℝ) + 1) * (η / (2 * (r : ℝ) + 2)) +
          (η / (2 * (r : ℝ) + 2)) / 3 =
          η * (2 * (r : ℝ) + 4 / 3) / (2 * (r : ℝ) + 2) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith
    linarith
  · intro hδ
    have hrpos : 0 < (r : ℝ) := by linarith
    have hκ : min (η / 4) (1 / 16) ≤ η / 4 := min_le_left _ _
    have h2 : 2 * (r : ℝ) * δ ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_left hδ (by linarith : 0 ≤ 2 * (r : ℝ))
      have hsimp : 2 * (r : ℝ) * (η / (8 * (r : ℝ))) = η / 4 := by
        field_simp [hrpos.ne']; ring
      linarith
    linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyTypicalPrimeIntervals
