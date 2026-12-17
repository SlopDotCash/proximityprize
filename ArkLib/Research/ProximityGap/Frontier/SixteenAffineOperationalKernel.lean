/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
import ArkLib.Research.ProximityGap.Frontier.SixteenAffineFourWitness
import ArkLib.Research.ProximityGap.Frontier.SixteenAffineMixedKernel
import ArkLib.Research.ProximityGap.Frontier.SixteenAffineEndpointField

/-! # The full operational 74–115 affine budget interval

The upper theorem applies to every injective 16-site grid in every characteristic.
The adjacent four-agreement failure is on every supplied smooth coset.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenAffineOperationalKernel
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
include hn

/-- Four agreements give more than any budget at most 115, at the prize
field size. The witnesses come from 116 quadratic messages. -/
theorem four_failure (low : 1 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 115) (δ : ℝ≥0)
    (hδ : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ := by
  classical
  let B := Fintype.card F / 2^128
  have qlarge : 2^128 ≤ Fintype.card F := by
    exact (Nat.mul_le_mul_right (2^128) low).trans (Nat.div_mul_le_self _ _)
  have room : 2 * (115+1).choose 2 <
      (Fintype.card F - Fintype.card I) * (115+1-B) := by
    have one : 1 ≤ 115+1-B := by dsimp [B]; omega
    have hq : 13356 < Fintype.card F := (by decide : 13356 < 2^128).trans_le qlarge
    rw [hn]
    have r : 2 * (115+1).choose 2 = 13340 := by norm_num [Nat.choose_two_right]
    rw [r]
    exact (by omega : 13340 < Fintype.card F - 16).trans_le
      (Nat.le_mul_of_pos_right _ one)
  have source : (115 : ℕ∞) < Lambda (ReedSolomon.code D (2+1) : Set (I → F))
      (((Fintype.card I - 4 : ℕ) : ℝ) / Fintype.card I) := by
    have bound := SixteenAffineFourWitness.list_lower D hn
    rw [hn]
    exact (by norm_num : (115 : ℕ∞) < 116).trans_le (by simpa using bound)
  obtain ⟨u,v,hcount⟩ := DeepListMcaTransfer.exists_bad_count_of_list D δ (k := 2)
    (t := 4) (B := B) (L := 115) (by decide) (by decide) (by rw [hn]; decide)
    hδ source room
  let G := univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)
  have lower := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D 2 : Set (I → F)) δ ![u,v] G (fun z hz => (mem_filter.mp hz).2)
  apply (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le
  apply le_trans _ lower
  exact ENNReal.div_le_div_right (by exact_mod_cast (show B+1 ≤ G.card from hcount)) _

/-- The scalar first failing error count is exactly 12 on the whole budget interval. -/
theorem scalar_iff (low : 74 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 115) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 12/16 := by
  classical
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4 ↔ 12/16 ≤ δ := by
    rw [hn]
    norm_num [tsub_mul,tsub_le_iff_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro safe
    exact lt_of_not_ge fun h =>
      (four_failure D hn (by omega) high δ (step.mpr h)).not_ge safe
  · intro hδ
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    apply (SixteenAffineMixedKernel.mca_five_count D (u 0) (u 1) hn δ ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))

/-- Every positive finite width has exactly the same literal nonjoint cutoff. -/
theorem positive_width_iff (low : 74 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 115) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 12/16 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The safe-radius supremum is 3/4; the endpoint itself is unsafe. -/
theorem threshold (low : 74 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 115) (width : ℕ) [NeZero width] :
    MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 12/16 := by
  classical
  apply MCAThresholdLedger.mcaDeltaStar_eq_of_good_below_of_bad_above _ _ (by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 16)]
    norm_num)
  · intro δ hδ
    exact (positive_width_iff D hn low high width δ).mpr hδ
  · intro δ hδ
    exact lt_of_not_ge fun h => hδ.not_gt ((positive_width_iff D hn low high width δ).mp h)

omit [ReedSolomon.Smooth D] in
/-- The independent list threshold is fourteen errors throughout this interval. -/
theorem list_iff (low : 74 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 115) (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 14/16 := by
  classical
  have hpack : (Fintype.card I).choose 2 / (2+1) ≤ Fintype.card F / 2^128 := by
    rw [hn]
    exact (by decide : Nat.choose 16 2 / 3 ≤ 74).trans low
  have h := ListInterpolationBoundary.prize_good_iff D (k := 2) (by decide)
    (by rw [hn]; decide) (m := width) hw hpack δ
  have bad : ¬ (Fintype.card I).choose 2 ≤ Fintype.card F / 2^128 := by
    rw [hn]
    norm_num [Nat.choose] at *
    omega
  rw [ite_eq_right bad] at h
  simpa only [hn,Nat.reduceSub,Nat.cast_ofNat] using h

omit hn in
/-- A completely certified budget-74 instance, without field hypotheses. -/
theorem certified_endpoint (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod SixteenAffineEndpointField.P)
      ((ReedSolomon.code SixteenAffineEndpointField.grid 2 : Set
        (SixteenAffineEndpointField.H → ZMod SixteenAffineEndpointField.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 12/16 := by
  apply positive_width_iff SixteenAffineEndpointField.grid SixteenAffineEndpointField.card_H
  · rw [ZMod.card,SixteenAffineEndpointField.budget]
  · rw [ZMod.card,SixteenAffineEndpointField.budget]
    decide

#print axioms four_failure
#print axioms scalar_iff
#print axioms positive_width_iff
#print axioms threshold
#print axioms list_iff
#print axioms certified_endpoint
end ProximityGap.SixteenAffineOperationalKernel
