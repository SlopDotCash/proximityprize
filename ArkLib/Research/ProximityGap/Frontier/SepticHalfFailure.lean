/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SepticHalfWitness
import ArkLib.Research.ProximityGap.Frontier.FourRateSmoothMca128
import ArkLib.Data.CodingTheory.ProximityGap.MCAWitnessSpread

/-! # Half-rate MCA fails at 11/32 on the second designated prime

One field parameter separates all 2,164,260,867 scheduled label requests.
All six core counts, off-core mismatches and same-site directions are checked
at the actual order-16 quotient of the named field.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.SepticHalf
open ArkLib.ProximityGap.PrizeShapePrimeP30Second (P prime_P)
open Polynomial Finset Code GrandChallenges
open scoped NNReal ENNReal
local instance : Fact (Nat.Prime P) := ⟨prime_P⟩

private theorem probability_lower {I J L : Type} [Fintype I] [Nonempty I] [Field L]
    [Fintype L] (D : I ↪ L) (k : ℕ) (δ : ℝ≥0)
    (u : WordStack L (Fin 2) I) (E : Finset J) (lab : J → L)
    (sep : Set.InjOn lab (↑E : Set J))
    (ok : ∀ j ∈ E,
      mcaEvent (F := L) (ReedSolomon.code D k : Set (I → L)) δ (u 0) (u 1) (lab j)) :
    (E.card : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ≤
      epsMCA (F := L) (ReedSolomon.code D k : Set (I → L)) δ := by
  classical
  rw [← card_image_of_injOn sep]
  apply MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set _ _ u
  intro γ hγ
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hγ
  exact ok j hj

attribute [local irreducible] events grid

/-- The mass comes from the actual 2,164,260,867 bad labels of one pair. -/
theorem probability :
    (total : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      epsMCA (F := F) (ReedSolomon.code grid K : Set (Site → F)) (11 / 32) := by
  classical
  obtain ⟨w, hw⟩ := parameter
  have h := probability_lower grid K (11 / 32) (received w) events (label w) hw (event w)
  rw [counts.2.1] at h
  exact h

/-- Strict violation on every order-2^30 smooth coset in the second named prime field. -/
theorem failure {I : Type} [Fintype I] [Nonempty I] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = N) (m : ℕ) [NeZero m] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := F) (A := Fin m → F)
        ((ReedSolomon.code D K : Set (I → F)) ^⋈ (Fin m)) (11 / 32) := by
  classical
  let _ : SampleableType F := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, SmoothDomainMcaEquivalence.mcaError_eq
    (CoreDefinitions.AffineLineGenerator F) D grid (hn.trans card_sites.symm),
    ← epsMCA_eq_mcaError]
  apply lt_of_lt_of_le _ probability
  have lo := (FourRateSmoothMca128.prize_band _ (Fintype.card_pos (α := F))).2
  apply lo.trans_le
  apply ENNReal.div_le_div_right
  have hq : Fintype.card F = P := ZMod.card P
  exact_mod_cast (show Fintype.card F / 2 ^ 128 + 1 ≤ total by rw [hq]; decide)

/-- Upper bound on the operational supremum, with strict failure at its boundary. -/
theorem ceiling {I : Type} [Fintype I] [Nonempty I] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = N) (m : ℕ) [NeZero m] :
    MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code D K : Set (I → F)) ^⋈ (Fin m))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤ 11 / 32 :=
  MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ (failure D hn m)

#print axioms ceiling
#print axioms probability
#print axioms failure

end ProximityGap.SepticHalf
