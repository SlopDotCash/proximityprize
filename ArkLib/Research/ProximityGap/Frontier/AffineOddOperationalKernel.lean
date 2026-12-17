/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
import ArkLib.Research.ProximityGap.Frontier.AffineOddMcaKernel
import ArkLib.Research.ProximityGap.Frontier.AffineOddEndpointField

/-! # The full odd-characteristic 1413–4959 affine budget interval -/
set_option autoImplicit false
namespace ProximityGap.AffineOddOperationalKernel
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) (hn : Fintype.card I = 32)
include hn

private theorem three_failure (high : Fintype.card F / 2^128 ≤ 4959)
    (δ : ℝ≥0) (hr : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 3) :
    ¬ epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  intro safe
  have qsmall : Fintype.card F < 2^256 := by
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^128)).mp
      (show Fintype.card F / 2^128 < 4960 by omega)
    exact h.trans_le (by decide)
  let _ : SampleableType F := SampleableType.ofFintype _
  let n := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let x := e.toEmbedding.trans D
  let s : ℝ≥0 := 1 - (3 : ℝ≥0) / n
  have hnpos : 0 < (n : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  have hrat : (3 : ℝ≥0) / n ≤ 1 := (div_le_one hnpos).mpr (by dsimp [n]; rw [hn]; norm_num)
  have hs : (1-s) * (Fintype.card (Fin n) : ℝ≥0) = 3 := by
    rw [Fintype.card_fin,tsub_tsub_cancel_of_le hrat,div_mul_cancel₀ _ hnpos.ne']
  rw [epsMCA_eq_epsMCA_one_of_le_succ D 2 (by convert hr using 1; norm_num),
    ArkLib.ProximityGap.Frontier.MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq
      e x D (fun _ => rfl)] at safe
  have h := (epsMCA_mono (F := F) (ReedSolomon.code x 2 : Set (Fin n → F))
    (show s ≤ 1 from tsub_le_self)).trans safe
  have test := BoundarySecurityBudget.mcaError_security128_iff x (by decide : 0 < 2) qsmall
    (δ := s) (by rw [hs]; norm_num) (by simpa using hs.le)
  rw [← epsMCA_eq_mcaError] at test
  have he : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 1/(2^128 : ℝ≥0∞) := by
    have hp : (prizeThreshold : ℝ≥0)=1/2^128 := by norm_num [prizeThreshold]
    rw [hp,ENNReal.coe_div (by positivity),ENNReal.coe_one,ENNReal.coe_pow,ENNReal.coe_ofNat]
  rw [he] at h
  have count := (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr (test.mp h)
  have cb : Nat.choose n 3=4960 := by dsimp [n]; rw [hn]; decide
  rw [cb] at count
  omega

/-- Every injective grid in odd characteristic, at every positive finite width. -/
theorem positive_width_iff (h2 : (2:F) ≠ 0) (low : 1413 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 4959) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 29/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 3 ↔ 29/32 ≤ δ := by
    rw [hn]
    norm_num [tsub_mul,tsub_le_iff_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro safe
    exact lt_of_not_ge fun h => three_failure D hn high δ (step.mpr h) safe
  · intro hδ
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    apply (AffineOddMcaKernel.mca_four_count h2 D (u 0) (u 1) hn δ ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 3 by omega))))

omit [Nonempty I] in
/-- A smooth 32-site coset automatically excludes characteristic two. -/
theorem smooth_two_ne_zero [ReedSolomon.Smooth D] : (2:F) ≠ 0 := by
  classical
  obtain ⟨e,_⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I e
  have hd : 32 ∣ Fintype.card F-1 := by
    rw [← hn,Fintype.card_congr e]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_units] using
      Subgroup.card_subgroup_dvd_card H
  have two := dvd_trans (by decide : 2 ∣ 32) hd
  apply Ring.two_ne_zero
  intro hc
  have even := FiniteField.even_card_of_char_two hc
  have pos := Fintype.card_pos (α := F)
  omega

/-- On smooth cosets the operational statement has no characteristic hypothesis. -/
theorem smooth_positive_width_iff [ReedSolomon.Smooth D]
    (low : 1413 ≤ Fintype.card F / 2^128) (high : Fintype.card F / 2^128 ≤ 4959)
    (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 29/32 :=
  positive_width_iff D hn (smooth_two_ne_zero D hn) low high width δ

/-- The safe-radius supremum is 29/32, with the endpoint itself excluded. -/
theorem threshold (h2 : (2:F) ≠ 0) (low : 1413 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 4959) (width : ℕ) [NeZero width] :
    MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 29/32 := by
  classical
  apply MCAThresholdLedger.mcaDeltaStar_eq_of_good_below_of_bad_above _ _ (by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 32)]
    norm_num)
  · intro δ hδ
    exact (positive_width_iff D hn h2 low high width δ).mpr hδ
  · intro δ hδ
    exact lt_of_not_ge fun h => hδ.not_gt ((positive_width_iff D hn h2 low high width δ).mp h)

/-- The list first failure is independently 31 errors on the same field interval. -/
theorem list_iff (low : 1413 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

omit hn in
/-- A certified budget-1413 instance with every positive width and no field premise. -/
theorem certified_endpoint (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineOddEndpointField.P)
      ((ReedSolomon.code AffineOddEndpointField.grid 2 : Set
        (AffineOddEndpointField.H → ZMod AffineOddEndpointField.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 29/32 := by
  apply positive_width_iff AffineOddEndpointField.grid AffineOddEndpointField.card_H
    AffineOddEndpointField.two_ne_zero
  · rw [ZMod.card,AffineOddEndpointField.budget]
  · rw [ZMod.card,AffineOddEndpointField.budget]
    decide

#print axioms positive_width_iff
#print axioms smooth_two_ne_zero
#print axioms smooth_positive_width_iff
#print axioms threshold
#print axioms list_iff
#print axioms certified_endpoint
end ProximityGap.AffineOddOperationalKernel
