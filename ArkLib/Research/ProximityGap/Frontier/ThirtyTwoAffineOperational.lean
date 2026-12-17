/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothFourSubsetWitness
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitThreshold
import ArkLib.Research.ProximityGap.Frontier.AffineBudgetPrime
import ArkLib.Research.ProximityGap.Frontier.ListInterpolationBoundary
import ArkLib.Research.ProximityGap.Frontier.AffineFourHitBound

/-! # Operational affine MCA endpoints on smooth thirty-two-site cosets

The finite support family is transferred to a literal nonjoint MCA witness,
and the conclusion quantifies over every positive interleaving width.
-/
set_option autoImplicit false
namespace ProximityGap.ThirtyTwoAffineOperational
open Finset GrandChallenges Code
open scoped NNReal ENNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]
    [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
include hn

/-- Four agreements give more than any budget at most 1127, at the prize
field size. The witnesses come from 1128 quadratic messages. -/
theorem four_failure (low : 1 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (δ : ℝ≥0)
    (hδ : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ := by
  classical
  let B := Fintype.card F / 2^128
  have qlarge : 2^128 ≤ Fintype.card F := by
    exact (Nat.mul_le_mul_right (2^128) low).trans (Nat.div_mul_le_self _ _)
  have room : 2 * (1127+1).choose 2 <
      (Fintype.card F - Fintype.card I) * (1127+1-B) := by
    have one : 1 ≤ 1127+1-B := by dsimp [B]; omega
    have hq : 1271288 < Fintype.card F := (by decide : 1271288 < 2^128).trans_le qlarge
    rw [hn]
    have r : 2 * (1127+1).choose 2 = 1271256 := by norm_num [Nat.choose_two_right]
    rw [r]
    exact (by omega : 1271256 < Fintype.card F - 32).trans_le
      (Nat.le_mul_of_pos_right _ one)
  have source : (1127 : ℕ∞) < Lambda (ReedSolomon.code D (2+1) : Set (I → F))
      (((Fintype.card I - 4 : ℕ) : ℝ) / Fintype.card I) := by
    have bound := SmoothFourSubsetWitness.list_lower D hn
    rw [hn]
    exact (by norm_num : (1127 : ℕ∞) < 1128).trans_le (by simpa using bound)
  obtain ⟨u,v,hcount⟩ := DeepListMcaTransfer.exists_bad_count_of_list D δ (k := 2)
    (t := 4) (B := B) (L := 1127) (by decide) (by decide) (by rw [hn]; decide)
    hδ source room
  let G := univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)
  have lower := MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D 2 : Set (I → F)) δ ![u,v] G (fun z hz => (mem_filter.mp hz).2)
  apply (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le
  apply le_trans _ lower
  exact ENNReal.div_le_div_right (by exact_mod_cast (show B+1 ≤ G.card from hcount)) _

/-- The shared-circuit charge and the exact support fiber give first failure
at 28 errors for every budget from 807 through 1127. -/
theorem scalar_iff (low : 807 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ 4 ↔ 28/32 ≤ δ := by
    rw [hn]
    norm_num [tsub_mul, tsub_le_iff_right]
    constructor <;> intro h <;> linarith
  constructor
  · intro safe
    exact lt_of_not_ge fun h => (four_failure D hn (by omega) high δ (step.mpr h)).not_ge safe
  · intro hδ
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    have cap : SharedCircuitPrice.cap (Fintype.card I) 2 5 ≤ Fintype.card F / 2^128 := by
      rw [hn]
      exact (by decide : SharedCircuitPrice.cap 32 2 5 ≤ 807).trans low
    apply SharedCircuitPrice.safe_of_cap D (k := 2) (t := 5) (by decide) cap δ (u 0) (u 1)
    intro S hS
    by_contra! h
    exact hδ.not_ge (step.mp (hS.trans (by exact_mod_cast (show S.card ≤ 4 by omega))))

/-- An end-to-end operational theorem, with no geometric price hypotheses. -/
theorem positive_width_iff (low : 807 ≤ Fintype.card F / 2^128)
    (high : Fintype.card F / 2^128 ≤ 1127) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := F) (A := Fin width → F)
      ((ReedSolomon.code D 2 : Set (I → F)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  classical
  rw [epsMCA_interleaved_eq]
  exact scalar_iff D hn low high δ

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
by 96 budgets. No smoothness or characteristic restriction is needed here. -/
theorem three_agreement_iff (low : 1538 ≤ Fintype.card F / 2^128)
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
    apply (AffineFourHitBound.mca_count_le D hn δ (u 0) (u 1) ?_).trans low
    intro S hs
    by_contra! h
    exact hδ.not_ge (step.mp (hs.trans (by exact_mod_cast (show S.card ≤ 3 by omega))))

/-- The operational supremum is 7/8; the endpoint itself fails. -/
theorem threshold (low : 807 ≤ Fintype.card F / 2^128)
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
/-- The list problem has its own, larger, strict cutoff on both intervals. -/
theorem list_iff (low : 496 ≤ Fintype.card F / 2^128)
    (width : ℕ) (hw : 0 < width) (δ : ℝ) :
    (Lambda (ListInterpolationBoundary.words D 2 width) δ : ENNReal) ≤
      ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F ↔ δ < 31/32 := by
  classical
  rw [FourRateList128.budget_cast]
  have cap : (Fintype.card I).choose 2 ≤ Fintype.card F / 2^128 := by
    rw [hn]
    exact (by decide : Nat.choose 32 2 ≤ 496).trans low
  have h := ListInterpolationBoundary.good_iff D (k := 2) (by decide)
    (by rw [hn]; decide) (m := width) hw ((Nat.div_le_self _ _).trans cap)
    (Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2^128)) δ
  rw [ite_eq_left cap] at h
  simpa only [hn, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] using h

omit hn in
/-- A concrete, kernel-certified sponsor-sized field in the four-budget extension.
This applies to every smooth 32-site coset in that field, with its supplied ordering. -/
theorem certified_prime {J : Type} [Fintype J] [Nonempty J]
    (E : J ↪ ZMod AffineBudgetPrime.P) [ReedSolomon.Smooth E]
    (hJ : Fintype.card J = 32) (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineBudgetPrime.P)
      ((ReedSolomon.code E 2 : Set (J → ZMod AffineBudgetPrime.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 := by
  apply positive_width_iff E hJ
  · rw [ZMod.card, AffineBudgetPrime.budget]
    decide
  · rw [ZMod.card, AffineBudgetPrime.budget]
    decide

omit hn in
/-- The independently certified subgroup realizes the exact endpoint at every width. -/
theorem certified_grid (width : ℕ) [NeZero width] (δ : ℝ≥0) :
    epsMCA (F := ZMod AffineBudgetPrime.P)
      ((ReedSolomon.code AffineBudgetPrime.grid 2 : Set
        (AffineBudgetPrime.H → ZMod AffineBudgetPrime.P)) ^⋈ (Fin width)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔ δ < 28/32 :=
  certified_prime AffineBudgetPrime.grid AffineBudgetPrime.card_H width δ

#print axioms four_failure
#print axioms positive_width_iff
#print axioms three_agreement_iff
#print axioms threshold
#print axioms list_iff
#print axioms certified_prime
#print axioms certified_grid
end ProximityGap.ThirtyTwoAffineOperational
