/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharedCircuitPrice
import ArkLib.Research.ProximityGap.Frontier.FourRateSmoothMca128
import ArkLib.Research.ProximityGap.Frontier.BoundarySecurityBudget
import ArkLib.Research.ProximityGap.Frontier._MCAReindexThresholdEquiv

/-! # Two adjacent MCA crossings from the shared-circuit bound -/

set_option autoImplicit false
namespace ProximityGap.SharedCircuitPrice
open GrandChallenges
open scoped NNReal ENNReal

/-- Integer upper bound at t agreements. -/
def cap (n k t : ℕ) : ℕ :=
  n.choose (k + 1) * (n - t + 1) / (t.choose (k + 1) + (n - t) * (t - 1).choose k)

variable {I F : Type} [Fintype I] [Nonempty I]
    [Field F] [Fintype F] (D : I ↪ F)

open Classical in
/-- A sufficient count test for all inputs requiring at least t agreements. -/
def SafeCount (dom : I ↪ F) (k t B : ℕ) : Prop :=
  ∀ (δ : ℝ≥0) (u v : I → F), (∀ S : Finset I,
      (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → t ≤ S.card) →
    (Finset.univ.filter (mcaEvent (F := F)
      (ReedSolomon.code dom k : Set (I → F)) δ u v)).card ≤ B

omit [Nonempty I] in
theorem safe_of_cap {k t B : ℕ} (hkt : k < t)
    (hu : cap (Fintype.card I) k t ≤ B) : SafeCount D k t B := by
  classical
  intro δ u v hδ
  have hp : 0 < t.choose (k + 1) := Nat.choose_pos hkt
  apply le_trans _ hu
  apply (Nat.le_div_iff_mul_le (Nat.add_pos_left hp _)).mpr
  exact mca_count_mul_le D k t δ u v (by omega) hδ

private theorem crossing {k t : ℕ}
    (hupper : SafeCount D k (t + 1) (Fintype.card F / 2 ^ 128))
    (hbad : ∀ δ : ℝ≥0, (1-δ) * (Fintype.card I : ℝ≥0) ≤ t →
      ¬ epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
            ((prizeThreshold : ℝ≥0) : ℝ≥0∞)) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔
        δ < ((Fintype.card I - t : ℕ) : ℝ≥0) / Fintype.card I := by
  classical
  have hn : (0 : ℝ≥0) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have step : (1-δ) * (Fintype.card I : ℝ≥0) ≤ t ↔
      ((Fintype.card I - t : ℕ) : ℝ≥0) / Fintype.card I ≤ δ := by
    rw [tsub_mul, one_mul, tsub_le_iff_right, div_le_iff₀ hn, Nat.cast_tsub, tsub_le_iff_right,
      add_comm]
  constructor
  · intro safe
    exact lt_of_not_ge fun h => hbad δ (step.mpr h) safe
  · intro hd
    apply le_trans ?_ (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).1
    apply epsMCA_le_of_badCount_le
    intro u
    apply hupper δ (u 0) (u 1)
    intro S hS
    by_contra! h
    exact (not_le_of_gt hd) (step.mp (hS.trans (by exact_mod_cast (show S.card ≤ t by omega))))

/-- Product-list violation at k+2 agreements and weighted safety at k+3.
The integer inequalities also handle non-prime fields. -/
theorem product_crossing [DecidableEq F] [ReedSolomon.Smooth D] {k : ℕ}
    (hk : 0 < k) (htn : k + 2 ≤ Fintype.card I)
    (hupper : SafeCount D k (k + 3) (Fintype.card F / 2 ^ 128))
    (hlower : Fintype.card I * (Fintype.card F / 2 ^ 128) < (Fintype.card I).choose (k + 2))
    (hroom : k * (Fintype.card F / 2 ^ 128 + 1).choose 2 < Fintype.card F - Fintype.card I)
    (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔
        δ < ((Fintype.card I - (k + 2) : ℕ) : ℝ≥0) / Fintype.card I := by
  classical
  apply crossing D (t := k + 2) hupper _ δ
  intro r hr
  let B := Fintype.card F / 2 ^ 128
  have band := FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))
  apply not_le_of_gt
  apply SmoothDeepMcaThreshold.lt_epsMCA_of_product D (k := k) (a := 0) (t := k + 2)
    (B := B) (L := B) hk rfl htn _ _ _ band.2 r hr
  · simpa only [pow_zero, Nat.mul_one] using hlower
  · rw [show B + 1 - B = 1 by omega, Nat.mul_one]
    exact hroom

/-- The circuit endpoint at k+1 and weighted safety at k+2, for all injective grids. -/
theorem boundary_crossing {k : ℕ}
    (hk : 0 < k) (hkn : k < Fintype.card I) (hq : Fintype.card F < 2 ^ 256)
    (hupper : cap (Fintype.card I) k (k + 2) ≤ Fintype.card F / 2 ^ 128)
    (hlower : Fintype.card F / 2 ^ 128 < (Fintype.card I).choose (k + 1)) (δ : ℝ≥0) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ↔
        δ < ((Fintype.card I - (k + 1) : ℕ) : ℝ≥0) / Fintype.card I := by
  classical
  apply crossing D (t := k + 1) (safe_of_cap D (by omega) hupper) _ δ
  intro r hr safe
  let _ : SampleableType F := SampleableType.ofFintype _
  let n := Fintype.card I
  let e := (Fintype.equivFin I).symm
  let x := e.toEmbedding.trans D
  let s : ℝ≥0 := 1 - ((k + 1 : ℕ) : ℝ≥0) / n
  have hn : 0 < (n : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  have hrat : ((k + 1 : ℕ) : ℝ≥0) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn)
  have hs : (1 - s) * (Fintype.card (Fin n) : ℝ≥0) = ((k + 1 : ℕ) : ℝ≥0) := by
    rw [Fintype.card_fin, tsub_tsub_cancel_of_le hrat, div_mul_cancel₀ _ hn.ne']
  rw [epsMCA_eq_epsMCA_one_of_le_succ D k (by simpa using hr),
    ArkLib.ProximityGap.Frontier.MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq
      e x D (fun _ => rfl)] at safe
  have h := (epsMCA_mono (F := F) (ReedSolomon.code x k : Set (Fin n → F))
    (show s ≤ 1 from tsub_le_self)).trans safe
  have test := BoundarySecurityBudget.mcaError_security128_iff x hk hq (δ := s)
    (by rw [hs]; exact_mod_cast Nat.lt_succ_self k) hs.le
  rw [← epsMCA_eq_mcaError] at test
  have he : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 1 / (2 ^ 128 : ℝ≥0∞) := by
    have hp : (prizeThreshold : ℝ≥0) = 1 / 2 ^ 128 := by norm_num [prizeThreshold]
    rw [hp, ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [he] at h
  exact (not_le_of_gt hlower) ((Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 128)).mpr (test.mp h))

#print axioms safe_of_cap
#print axioms product_crossing
#print axioms boundary_crossing

end ProximityGap.SharedCircuitPrice
