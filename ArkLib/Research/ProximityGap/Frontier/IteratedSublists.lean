-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/iterated-sublists.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IteratedSublists

/-!
# Iterated Sublist Overlap Inequalities

Standalone algebraic identities and binomial decompositions from
`iterated-sublists.md`.
-/

/-- Variance identity behind the weighted overlap step:
`∑ (a_i * b_i) = M * a * b - ∑ (a_i - a)^2` when `a_i + b_i = a + b` and `∑ a_i = M * a`. -/
theorem is_cov_identity {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ma mb : ℝ)
    (hsum_const : ∀ i ∈ S, a i + b i = ma + mb)
    (hmean : ∑ i ∈ S, a i = (S.card : ℝ) * ma) :
    ∑ i ∈ S, a i * b i = (S.card : ℝ) * ma * mb - ∑ i ∈ S, (a i - ma) ^ 2 := by
  have hterm : ∀ i ∈ S,
      a i * b i = ma * mb + (mb - ma) * (a i - ma) - (a i - ma) ^ 2 := by
    intro i hi
    have hbi : b i = ma + mb - a i := by linarith [hsum_const i hi]
    rw [hbi]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hzero : ∑ i ∈ S, (a i - ma) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmean, sub_self]
  rw [← Finset.mul_sum, hzero, mul_zero, add_zero]
  ring

/-- Since squares are nonnegative, `∑ a_i * b_i ≤ |S| * ma * mb`. -/
theorem is_cov_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ma mb : ℝ)
    (hsum_const : ∀ i ∈ S, a i + b i = ma + mb)
    (hmean : ∑ i ∈ S, a i = (S.card : ℝ) * ma) :
    ∑ i ∈ S, a i * b i ≤ (S.card : ℝ) * ma * mb := by
  rw [is_cov_identity S a b ma mb hsum_const hmean]
  have hnn : 0 ≤ ∑ i ∈ S, (a i - ma) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- Pascal decomposition `C(r + s, r) = C(r + s - 1, r - 1) + C(r + s - 1, r)`. -/
theorem is_pascal_split (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.choose (r + s) r = Nat.choose (r + s - 1) (r - 1) + Nat.choose (r + s - 1) r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h1 : r'.succ + s'.succ = (r' + s' + 1).succ := by omega
  have h2 : r'.succ + s'.succ - 1 = r' + s' + 1 := by omega
  rw [h2, h1, Nat.succ_sub_one]
  exact Nat.choose_succ_succ (r' + s' + 1) r'

/-- Supporting-line step bound for the first child family with slope `c ≥ 0`. -/
theorem is_supporting_line_bound (M a b j c s L cov : ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) (hcov : cov ≤ M * a * b)
    (hsum : j * M * a - (c / s) * cov ≤ L * (a + b)) :
    j * M * a - (c / s) * (M * a * b) ≤ L * (a + b) := by
  have hcs : 0 ≤ c / s := div_nonneg hc (le_of_lt hs)
  have hmul : (c / s) * cov ≤ (c / s) * (M * a * b) := mul_le_mul_of_nonneg_left hcov hcs
  linarith

/-- Monotonicity of the deeper-check agreement counts across caps `131..134`. -/
theorem is_cap_table_mono :
    (547115868 : ℕ) ≤ 557709030 ∧
    (557709030 : ℕ) ≤ 580409238 ∧
    (580409238 : ℕ) ≤ 633236802 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.IteratedSublists
