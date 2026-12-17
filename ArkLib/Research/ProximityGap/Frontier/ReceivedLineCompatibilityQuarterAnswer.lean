/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarterAnswer
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityQuarterSafety

/-! # Improved operational P2 quarter-rate interval

This consumes the shared companion-degree safety theorem and the existing smooth
four-cubic failure. It asserts an interval for the actual first failure,
not an exact endpoint. P2 is the named field just above 2^159, distinct from the BLS regime.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.ReceivedLineCompatibilityQuarterAnswer
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open SecondPrimeQuarterAnswer
open ArkLib.ProximityGap.Frontier
open SecondPrimeSmoothSeed (N)
open scoped NNReal ENNReal
local instance : Fact p₂.Prime := ⟨ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P⟩

/-- The new safety endpoint holds on every injective P2 grid. -/
theorem quarter_safe {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ ZMod p₂) (hn : Fintype.card I = N) :
    epsMCA (F := ZMod p₂) (ReedSolomon.code D 268435456 : Set (I → ZMod p₂))
      (gridPt (ι := I) 531865250) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hs := (ReceivedLineCompatibilityQuarterSafety.quarter_safety D hn
    (by rw [ZMod.card]; decide) (by rw [ZMod.ringChar_zmod_n]; decide) 1).1
  rw [epsMCA_interleaved_eq] at hs
  rw [threshold_eq, gridPt, hn]
  norm_num only [N, Nat.cast_pow, Nat.cast_ofNat] at hs ⊢
  exact hs

/-- Every smooth P2 domain of size `2^30` has first quarter-rate MCA failure
in `[531865251,553648129]` at tolerance `2^-128`. -/
theorem quarter_answer {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ ZMod p₂) [ReedSolomon.Smooth D] (hn : Fintype.card I = N) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) 268435456 = some e ∧
        531865251 ≤ e.val ∧ e.val ≤ 553648129 := by
  classical
  let _ : SampleableType (ZMod p₂) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hup⟩ := SecondPrimeQuarterAnswer.quarter_answer D hn
  have hs := quarter_safe D hn
  rw [epsMCA_eq_mcaError] at hs
  exact ⟨e, he, mca_floor_of_safe D (by rw [hn]; decide) hs he, hup⟩

#print axioms quarter_safe
#print axioms quarter_answer
end ProximityGap.ReceivedLineCompatibilityQuarterAnswer
