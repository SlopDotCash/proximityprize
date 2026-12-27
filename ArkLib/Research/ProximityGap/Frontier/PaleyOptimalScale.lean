/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# What choosing the fifth site can change (`paley-optimal-scale.md`)

Standalone Mathlib-only formalization of the stable nuclear-norm mask bound, the Markov-truncation
product-mixture component lower bound, and the exponent-barrier arithmetic from
`docs/research/proximity-gap/paley-optimal-scale.md`:

1. **`stable_nuclear_norm_lower_bound`:** if `pairP - pairQ ≤ ξ`, `pairQ ≤ opNormM * nucNormQ`,
   `opNormM ≤ D`, `0 < D`, and `0 ≤ nucNormQ`, proves `(pairP - ξ) / D ≤ nucNormQ`. Also records
   the rank-Frobenius corollary when `nucNormQ ≤ Real.sqrt r * frobQ`.
2. **`product_mixture_component_lower_bound`:** for finite arrays `P, Q : Fin n → Fin n → ℝ`
   representing probability distributions with `rowP i ≤ 1 / M` (`0 < M`), `P` supported on a
   zero-one mask `mask : Fin n → Fin n → ℝ` having column sums `∑ i, mask i j ≤ D` (`0 < D`),
   total variation bound `∑ i, ∑ j, max 0 (P i j - Q i j) ≤ η` (and symmetrically for `Q - P`),
   and a `k`-component product mixture `Q i j = ∑ a : Fin k, lam a * f a i * g a j` with
   `lam a, f a i, g a j ≥ 0` and `∑ j, g a j = 1`, proves:
   `(1 - 3 * η) * M / (2 * D) ≤ (k : ℝ)`.
3. **`barrier_exponent_checks`:** proves the exponent comparisons for the `1/8`, `1/6`, and `3/16`
   barriers (`(1/2) - 4*(1/8) = 0`, `(1/2) - 3*(1/6) = 0`, `(3/10) - (8/5)*(3/16) = 0`).

This file does NOT formalize multiplicative Fourier diagonalization, convexity averaging to `P_0`,
matrix nuclear/operator norm duality, or the injectivity of the fifth-site scaling law (hence the
hypotheses on row marginals `1/M` and duality pairing `pairQ ≤ opNormM * nucNormQ` are assumed
directly).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyOptimalScale

/-! ### 1. Stable nuclear-norm and rank-Frobenius lower bounds -/

theorem stable_nuclear_norm_lower_bound
    (piR ξ D opNormM nucNormQ pairP pairQ sqrtRank frobQ : ℝ)
    (hD : 0 < D) (hpi : piR ≤ pairP) (herr : pairP - pairQ ≤ ξ)
    (hdual : pairQ ≤ opNormM * nucNormQ) (hop : opNormM ≤ D) (hnuc : 0 ≤ nucNormQ)
    (hfr : nucNormQ ≤ sqrtRank * frobQ) :
    (piR - ξ) / D ≤ nucNormQ ∧ (piR - ξ) / D ≤ sqrtRank * frobQ := by
  have h1 : piR - ξ ≤ D * nucNormQ := by
    have hmul : opNormM * nucNormQ ≤ D * nucNormQ := mul_le_mul_of_nonneg_right hop hnuc
    linarith
  have h2 : (piR - ξ) / D ≤ nucNormQ := (div_le_iff₀ hD).mpr (by linarith)
  exact ⟨h2, h2.trans hfr⟩

/-! ### 2. Markov-truncation product-mixture lower bound -/

theorem product_mixture_component_lower_bound {n k : ℕ}
    (P Q mask : Fin n → Fin n → ℝ)
    (lam : Fin k → ℝ) (f g : Fin k → Fin n → ℝ)
    (M D η : ℝ) (hM : 0 < M) (hD : 0 < D)
    (hPsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hProw : ∀ i : Fin n, ∑ j : Fin n, P i j ≤ 1 / M)
    (hmask01 : ∀ i j, 0 ≤ mask i j ∧ mask i j ≤ 1)
    (hPmask_eq : ∀ i j, P i j * mask i j = P i j)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, mask i j ≤ D)
    (htv_pq : ∑ i : Fin n, ∑ j : Fin n, max 0 (P i j - Q i j) ≤ η)
    (htv_qp : ∑ i : Fin n, ∑ j : Fin n, max 0 (Q i j - P i j) ≤ η)
    (hlam : ∀ a, 0 ≤ lam a) (hf : ∀ a i, 0 ≤ f a i) (hg : ∀ a j, 0 ≤ g a j)
    (hgsum : ∀ a, ∑ j : Fin n, g a j = 1)
    (hQ : ∀ i j, Q i j = ∑ a : Fin k, lam a * f a i * g a j) :
    (1 - 3 * η) * M / (2 * D) ≤ (k : ℝ) := by
  classical
  let qrow : Fin n → ℝ := fun i => ∑ j : Fin n, Q i j
  let prow : Fin n → ℝ := fun i => ∑ j : Fin n, P i j
  let Bad : Finset (Fin n) := Finset.univ.filter fun i => 2 * prow i < qrow i
  let Good : Finset (Fin n) := Finset.univ.filter fun i => ¬ (2 * prow i < qrow i)
  have hQ_nn : ∀ i j, 0 ≤ Q i j := fun i j => by
    rw [hQ i j]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (hlam a) (hf a i)) (hg a j)
  -- Step 1: Total Q-mass on Bad rows is at most 2 * η.
  have hbad_le : ∑ i ∈ Bad, qrow i ≤ 2 * η := by
    have h1 : ∀ i ∈ Bad, qrow i ≤ 2 * ∑ j : Fin n, max 0 (Q i j - P i j) := by
      intro i hi
      have hbi : 2 * prow i < qrow i := (Finset.mem_filter.mp hi).2
      have hdiff : qrow i - prow i ≤ ∑ j : Fin n, max 0 (Q i j - P i j) := by
        dsimp only [qrow, prow]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => le_max_right 0 (Q i j - P i j)
      linarith
    calc ∑ i ∈ Bad, qrow i
        ≤ ∑ i ∈ Bad, 2 * ∑ j : Fin n, max 0 (Q i j - P i j) := Finset.sum_le_sum h1
      _ = 2 * ∑ i ∈ Bad, ∑ j : Fin n, max 0 (Q i j - P i j) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin n, ∑ j : Fin n, max 0 (Q i j - P i j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
          exact Finset.sum_nonneg fun j _ => le_max_left 0 _
      _ ≤ 2 * η := by linarith
  -- Step 2: Total masked Q-mass is at least 1 - η.
  have hmask_tot : 1 - η ≤ ∑ i : Fin n, ∑ j : Fin n, Q i j * mask i j := by
    have hgap : (∑ i : Fin n, ∑ j : Fin n, P i j) -
        (∑ i : Fin n, ∑ j : Fin n, Q i j * mask i j) ≤ η := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin n, ((∑ j : Fin n, P i j) - ∑ j : Fin n, Q i j * mask i j)
          = ∑ i : Fin n, ∑ j : Fin n, (P i j - Q i j) * mask i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sub_mul, hPmask_eq i j]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, max 0 (P i j - Q i j) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hm := hmask01 i j
            have hle1 : (P i j - Q i j) * mask i j ≤ max 0 (P i j - Q i j) * mask i j :=
              mul_le_mul_of_nonneg_right (le_max_right 0 _) hm.1
            have hle2 : max 0 (P i j - Q i j) * mask i j ≤ max 0 (P i j - Q i j) * 1 :=
              mul_le_mul_of_nonneg_left hm.2 (le_max_left 0 _)
            linarith
        _ ≤ η := htv_pq
    linarith
  -- Step 3: Remaining masked Q-mass on Good rows is at least 1 - 3 * η.
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, Q i j * mask i j =
      (∑ i ∈ Good, ∑ j : Fin n, Q i j * mask i j) +
      (∑ i ∈ Bad, ∑ j : Fin n, Q i j * mask i j) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => ¬ (2 * prow i < qrow i))
      (fun i : Fin n => ∑ j : Fin n, Q i j * mask i j)).symm
    convert h using 3
    ext i
    simp [Bad]
  have hbad_mask : ∑ i ∈ Bad, ∑ j : Fin n, Q i j * mask i j ≤ ∑ i ∈ Bad, qrow i := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc Q i j * mask i j ≤ Q i j * 1 := mul_le_mul_of_nonneg_left (hmask01 i j).2 (hQ_nn i j)
      _ = Q i j := mul_one _
  have hgood_lb : 1 - 3 * η ≤ ∑ i ∈ Good, ∑ j : Fin n, Q i j * mask i j := by linarith
  -- Step 4: Each component contributes at most 2 * D / M on Good rows.
  have hgood_ub : ∑ i ∈ Good, ∑ j : Fin n, Q i j * mask i j ≤ (k : ℝ) * (2 * D / M) := by
    have hcomp_row : ∀ a : Fin k, ∀ i ∈ Good, lam a * f a i ≤ 2 / M := by
      intro a i hi
      have hgi : qrow i ≤ 2 * prow i := not_lt.mp (Finset.mem_filter.mp hi).2
      have hqsum : qrow i = ∑ b : Fin k, lam b * f b i := by
        dsimp only [qrow]
        calc ∑ j : Fin n, Q i j
            = ∑ j : Fin n, ∑ b : Fin k, lam b * f b i * g b j := by
                refine Finset.sum_congr rfl fun j _ => hQ i j
          _ = ∑ b : Fin k, ∑ j : Fin n, lam b * f b i * g b j := Finset.sum_comm
          _ = ∑ b : Fin k, (lam b * f b i) * ∑ j : Fin n, g b j := by
                refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ b : Fin k, lam b * f b i := by
                refine Finset.sum_congr rfl fun b _ => by rw [hgsum b, mul_one]
      have hle_sum : lam a * f a i ≤ ∑ b : Fin k, lam b * f b i :=
        Finset.single_le_sum (fun b _ => mul_nonneg (hlam b) (hf b i)) (Finset.mem_univ a)
      have hpr := hProw i
      dsimp only [prow] at hgi
      have h2m : 2 * (1 / M) = 2 / M := by ring
      linarith
    calc ∑ i ∈ Good, ∑ j : Fin n, Q i j * mask i j
        = ∑ i ∈ Good, ∑ j : Fin n, ∑ a : Fin k, (lam a * f a i) * (g a j * mask i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hQ i j, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin k, ∑ i ∈ Good, ∑ j : Fin n, (lam a * f a i) * (g a j * mask i j) := by
            conv_lhs =>
              arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ ≤ ∑ a : Fin k, (2 * D / M) := by
            refine Finset.sum_le_sum fun a _ => ?_
            calc ∑ i ∈ Good, ∑ j : Fin n, (lam a * f a i) * (g a j * mask i j)
                ≤ ∑ i ∈ Good, ∑ j : Fin n, (2 / M) * (g a j * mask i j) := by
                    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
                    exact mul_le_mul_of_nonneg_right (hcomp_row a i hi)
                      (mul_nonneg (hg a j) (hmask01 i j).1)
              _ = (2 / M) * ∑ j : Fin n, g a j * (∑ i ∈ Good, mask i j) := by
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
              _ ≤ (2 / M) * ∑ j : Fin n, g a j * D := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                      (by positivity)
                    refine mul_le_mul_of_nonneg_left ?_ (hg a j)
                    calc ∑ i ∈ Good, mask i j
                        ≤ ∑ i : Fin n, mask i j :=
                            Finset.sum_le_univ_sum_of_nonneg fun i => (hmask01 i j).1
                      _ ≤ D := hcol j
              _ = (2 / M) * ((∑ j : Fin n, g a j) * D) := by rw [← Finset.sum_mul]
              _ = 2 * D / M := by rw [hgsum a, one_mul]; ring
      _ = (k : ℝ) * (2 * D / M) := by simp
  have hcomb : 1 - 3 * η ≤ (k : ℝ) * (2 * D / M) := hgood_lb.trans hgood_ub
  have h2D : 0 < 2 * D := by linarith
  rw [div_le_iff₀ h2D]
  have hmul := mul_le_mul_of_nonneg_right hcomb hM.le
  have hsimp : (k : ℝ) * (2 * D / M) * M = (k : ℝ) * (2 * D) := by
    field_simp [hM.ne']
  linarith

/-! ### 3. Power-saving barrier exponents -/

theorem barrier_exponent_checks :
    (1 / 2 : ℚ) - 4 * (1 / 8) = 0 ∧
    (1 / 2 : ℚ) - 3 * (1 / 6) = 0 ∧
    (3 / 10 : ℚ) - (8 / 5) * (3 / 16) = 0 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyOptimalScale
