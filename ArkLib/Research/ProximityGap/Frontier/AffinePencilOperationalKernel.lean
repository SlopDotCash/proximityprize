/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
import ArkLib.Research.ProximityGap.Frontier.AffinePencilMcaKernel
import ArkLib.Research.ProximityGap.Frontier.AffinePencilEndpointField

/-! # The full operational 686–1127 affine budget interval

The upper theorem applies to every injective 32-site grid in every characteristic.
The adjacent four-agreement failure is on every supplied smooth coset.
-/
set_option autoImplicit false
namespace ProximityGap.AffinePencilOperationalKernel
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

/-- The scalar first failing error count is exactly 28 on the whole budget interval. -/
theorem scalar_iff (low : 686 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4 ↔ 28/32 ≤ δ := by
    rw [hn]
    norm_num [tsub_mul,tsub_le_iff_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro safe
    exact lt_of_not_ge fun h =>
      (ThirtyTwoAffineOperational.four_failure D hn (by omega) high δ (step.mpr h)).not_ge safe
  · intro hδ
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    apply (AffinePencilMcaKernel.mca_five_count D (u 0) (u 1) hn δ ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))

/-- Every positive finite width has exactly the same literal nonjoint cutoff. -/
theorem positive_width_iff (low : 686 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The safe-radius supremum is 7/8; the endpoint itself is unsafe. -/
theorem threshold (low : 686 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] :
    MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 28/32 := by
  classical
  apply MCAThresholdLedger.mcaDeltaStar_eq_of_good_below_of_bad_above _ _ (by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 32)]
    norm_num)
  · intro δ hδ
    exact (positive_width_iff D hn low high width δ).mpr hδ
  · intro δ hδ
    exact lt_of_not_ge fun h => hδ.not_gt ((positive_width_iff D hn low high width δ).mp h)

omit [ReedSolomon.Smooth D] in
/-- List decoding has its independently established endpoint at 31 errors. -/
theorem list_iff (low : 686 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

omit hn in
/-- A completely certified budget-686 instance, without field hypotheses. -/
theorem certified_endpoint (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffinePencilEndpointField.P)
      ((ReedSolomon.code AffinePencilEndpointField.grid 2 : Set
        (AffinePencilEndpointField.H → ZMod AffinePencilEndpointField.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply positive_width_iff AffinePencilEndpointField.grid AffinePencilEndpointField.card_H
  · rw [ZMod.card,AffinePencilEndpointField.budget]
  · rw [ZMod.card,AffinePencilEndpointField.budget]
    decide

#print axioms scalar_iff
#print axioms positive_width_iff
#print axioms threshold
#print axioms list_iff
#print axioms certified_endpoint
end ProximityGap.AffinePencilOperationalKernel
