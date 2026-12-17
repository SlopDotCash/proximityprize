/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirtyTwoAffineOperational
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound
import ArkLib.Research.ProximityGap.Frontier.AffineLowerEndpointFields

/-! # Operational smooth affine cutoff from full-core exclusion

The upper estimate is unconditional on every injective grid. The lower witness
uses the exact common-product family on each supplied smooth coset.
-/
set_option autoImplicit false
namespace ProximityGap.AffineCoreOperational
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

/-- At budgets 705 through 1127 the scalar MCA first failure is exactly 28 errors. -/
theorem scalar_iff (low : 705 ≤ Fintype.card F / 2^128)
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
    apply (AffineGeometricMcaBound.mca_five_count D (u 0) (u 1) hn δ ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))

/-- The literal nonjoint operational result at every positive width. -/
theorem positive_width_iff (low : 705 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

/-- The good radii have supremum 7/8, with equality excluded. -/
theorem threshold (low : 705 ≤ Fintype.card F / 2^128)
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

/-- The independently determined list endpoint on this same field interval. -/
theorem list_iff (low : 705 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 :=
  ThirtyTwoAffineOperational.list_iff D hn (by omega) width hw δ

omit [ReedSolomon.Smooth D] in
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
  rw [epsMCA_eq_epsMCA_one_of_le_succ D 2 (by convert hr using 1 <;> norm_num),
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

omit [ReedSolomon.Smooth D] in
/-- Actual full-core geometry improves the unconditional operational crossing
below the prior 1538 bound. No smoothness or characteristic restriction is needed here. -/
theorem three_agreement_iff (low : 1419 ≤ Fintype.card F / 2^128)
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
    apply (AffineGeometricMcaBound.mca_four_count D (u 0) (u 1) hn δ ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 3 by omega))))

omit hn in
/-- A certified 138-bit prime at the new five-agreement safety floor. -/
theorem certified_five (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineLowerEndpointFields.Five.P)
      ((ReedSolomon.code AffineLowerEndpointFields.Five.grid 2 : Set
        (AffineLowerEndpointFields.Five.H → ZMod AffineLowerEndpointFields.Five.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply positive_width_iff AffineLowerEndpointFields.Five.grid AffineLowerEndpointFields.Five.card_H
  · rw [ZMod.card,AffineLowerEndpointFields.Five.budget]
  · rw [ZMod.card,AffineLowerEndpointFields.Five.budget]
    decide

omit hn in
/-- A certified 139-bit prime at the new four-agreement safety floor. -/
theorem certified_four (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineLowerEndpointFields.Four.P)
      ((ReedSolomon.code AffineLowerEndpointFields.Four.grid 2 : Set
        (AffineLowerEndpointFields.Four.H → ZMod AffineLowerEndpointFields.Four.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 29/32 := by
  apply three_agreement_iff AffineLowerEndpointFields.Four.grid AffineLowerEndpointFields.Four.card_H
  · rw [ZMod.card,AffineLowerEndpointFields.Four.budget]
  · rw [ZMod.card,AffineLowerEndpointFields.Four.budget]
    decide

#print axioms certified_five
#print axioms certified_four
#print axioms three_agreement_iff
#print axioms scalar_iff
#print axioms positive_width_iff
#print axioms threshold
#print axioms list_iff
end ProximityGap.AffineCoreOperational
