/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges
import ArkLib.Research.ProximityGap.RankReview
import ArkLib.Research.ProximityGap.Frontier.FourRateList128
import ArkLib.Research.ProximityGap.Frontier.SmoothWidthBudget
import ArkLib.Research.ProximityGap.Frontier.SmoothWidthBlocks

/-! # All four list budgets reduce to the scalar budget on every smooth domain

Short domains are handled by projection alone. On the long domains the
quotient of size `2^130` has enough punctured subsets to prevent a gap
between the projection theorem and a scalar failure witness.
-/

namespace ProximityGap.InterleavedListProjection

open Code
open scoped ENNReal

private theorem short_dimensions (n : ℕ) (hn : 2 ^ 128 < n) (h : n < 2 ^ 130)
    (i : Fin 4) :
    0 < n / prizeDenominator i ∧ n - n / prizeDenominator i ≤ 4 * 2 ^ 128 - 3 := by
  have hd : prizeDenominator i = 2 ∨ prizeDenominator i = 4 ∨
      prizeDenominator i = 8 ∨ prizeDenominator i = 16 := by fin_cases i <;> decide
  rcases hd with h2|h4|h8|h16
  · rw [h2]; omega
  · rw [h4]; omega
  · rw [h8]; omega
  · rw [h16]; omega

private theorem long_dimensions (s : ℕ) (i : Fin 4) :
    ∃ j : ℕ, 2 ^ 126 ≤ j ∧ j ≤ 2 ^ 129 ∧
      s * 2 ^ 130 / prizeDenominator i = j * s := by
  have hd : prizeDenominator i = 2 ∨ prizeDenominator i = 4 ∨
      prizeDenominator i = 8 ∨ prizeDenominator i = 16 := by fin_cases i <;> decide
  rcases hd with h2|h4|h8|h16
  · rw [h2]; exact ⟨2 ^ 129, by omega, by omega, by omega⟩
  · rw [h4]; exact ⟨2 ^ 128, by omega, by omega, by omega⟩
  · rw [h8]; exact ⟨2 ^ 127, by omega, by omega, by omega⟩
  · rw [h16]; exact ⟨2 ^ 126, by omega, by omega, by omega⟩

/-- For any smooth domain and any of the four prize dimensions, every
positive-width list passes the security budget exactly when the scalar list
does. The field may have up to `340 * 2^120` bits in the exponent bound. -/
theorem prize_rs_budget_iff_of_smooth {ι F : Type} [Fintype ι] [Nonempty ι]
    [Field F] [Fintype F] [DecidableEq F] (D : ι ↪ F) [ReedSolomon.Smooth D]
    {x : ℕ} (hq : Nat.card F ≤ 2 ^ x) (hx : x ≤ 340 * 2 ^ 120)
    (i : Fin 4) {m : ℕ} (hm : 0 < m) (δ : ℝ) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D (prizeDimension (ι := ι) i) : Set (ι → F))) δ ≤
        (Nat.card F / 2 ^ 128 : ℕ) ↔
      Lambda (ReedSolomon.code D (prizeDimension (ι := ι) i) : Set (ι → F)) δ ≤
        (Nat.card F / 2 ^ 128 : ℕ) := by
  have : NeZero m := ⟨hm.ne'⟩
  rcases le_or_gt (Fintype.card ι) (2 ^ 128) with hn|hn
  · exact list_budget_iff_of_length_le _ δ (by decide : 1 < 2 ^ 128) hn
  rcases lt_or_ge (Fintype.card ι) (2 ^ 130) with h|h
  · obtain ⟨hk, hr⟩ := short_dimensions _ hn h i
    exact prize_rs_budget_iff_of_redundancy D hk (Nat.div_le_self _ _) hm hr δ
  obtain ⟨b, hb⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  have hbig : 130 ≤ b := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge (hb ▸ h)
  have hdvd : 2 ^ 130 ∣ Fintype.card ι := hb.symm ▸ pow_dvd_pow 2 hbig
  obtain ⟨s, hs⟩ := hdvd
  rw [Nat.mul_comm] at hs
  have hpos : 0 < s := Nat.pos_of_mul_pos_right (hs ▸ Fintype.card_pos (α := ι))
  obtain ⟨j, hl, hr, hj⟩ := long_dimensions s i
  have hk : prizeDimension (ι := ι) i = j * s := by rw [prizeDimension, hs, hj]
  rw [hk]
  exact prize_rs_budget_iff_of_smooth_quotient D hpos hs ⟨130, rfl⟩
    (by omega) (by omega) (by omega) (SmoothWidthBlocks.four_rates hq hx hl hr) hm δ

open ProximityPrize
open scoped NNReal

/-- The operational first failure, including its possible all-safe value, is
identical for every pair of positive widths on the same smooth domain. -/
theorem smooth_listAnswer_eq {ι F : Type} [Fintype ι] [Nonempty ι]
    [Field F] [Fintype F] [DecidableEq F] (D : ι ↪ F) [ReedSolomon.Smooth D]
    {x : ℕ} (hq : Nat.card F ≤ 2 ^ x) (hx : x ≤ 340 * 2 ^ 120)
    (i : Fin 4) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := ι) i) m =
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := ι) i) m' := by
  have hk : prizeDimension (ι := ι) i ≤ Fintype.card ι := Nat.div_le_self _ _
  have ha := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0) _ m hk
  have hb := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0) _ m' hk
  apply FullPrizeReview.correctBoundary_unique Fintype.card_pos ha
  intro δ hδ
  refine Iff.trans ?_ (hb δ hδ)
  have h := (prize_rs_budget_iff_of_smooth D hq hx i hm δ).trans
    (prize_rs_budget_iff_of_smooth D hq hx i hm' δ).symm
  rw [Nat.card_eq_fintype_card] at h
  exact (FourRateList128.budget_cast (Fintype.card F) _).trans
    (h.trans (FourRateList128.budget_cast (Fintype.card F) _).symm)

end ProximityGap.InterleavedListProjection

#print axioms ProximityGap.InterleavedListProjection.prize_rs_budget_iff_of_smooth
#print axioms ProximityGap.InterleavedListProjection.smooth_listAnswer_eq
