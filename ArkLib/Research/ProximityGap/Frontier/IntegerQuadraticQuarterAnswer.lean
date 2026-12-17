/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarterAnswer
import ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticQuarterSafety

/-! # Improved operational P2 quarter-rate interval

This consumes the integer core-union safety theorem and the existing smooth
four-cubic failure. It asserts an interval for the actual first failure,
not an exact endpoint. P2 is the named 159-bit field, not the BLS regime.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.IntegerQuadraticQuarterAnswer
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
      (gridPt (ι := I) 530118620) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hs := (IntegerQuadraticQuarterSafety.quarter_safety D hn
    (by rw [ZMod.card]; decide) (by rw [ZMod.ringChar_zmod_n]; decide) 1).1
  rw [epsMCA_interleaved_eq] at hs
  rw [threshold_eq, gridPt, hn]
  norm_num only [N, Nat.cast_pow, Nat.cast_ofNat] at hs ⊢
  exact hs

/-- Every smooth P2 domain of size `2^30` has first quarter-rate MCA failure
in `[530118621,553648129]` at tolerance `2^-128`. -/
theorem quarter_answer {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ ZMod p₂) [ReedSolomon.Smooth D] (hn : Fintype.card I = N) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) 268435456 = some e ∧
        530118621 ≤ e.val ∧ e.val ≤ 553648129 := by
  classical
  let _ : SampleableType (ZMod p₂) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hup⟩ := SecondPrimeQuarterAnswer.quarter_answer D hn
  have hs := quarter_safe D hn
  rw [epsMCA_eq_mcaError] at hs
  exact ⟨e, he, mca_floor_of_safe D (by rw [hn]; decide) hs he, hup⟩

/-- Scalar and arbitrary positive-width maximum lists agree throughout the
larger range implied by the new MCA safety endpoint. No list size is asserted. -/
theorem quarter_lambda {I κ : Type} [Fintype I] [Nonempty I] [Finite κ] [Nonempty κ]
    (D : I ↪ ZMod p₂) (hn : Fintype.card I = N) {δ : ℝ}
    (hδ : δ * (2 ^ 30 : ℝ) < 667712495) :
    let C := (ReedSolomon.code D 268435456 : Set (I → ZMod p₂))
    Lambda (interleavedCodeSet (κ := κ) C) δ = Lambda C δ := by
  classical
  let _ := Fintype.ofFinite κ
  have hm := lt_of_le_of_lt (quarter_safe D hn)
    (show ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < 1 by norm_num [prizeThreshold])
  apply McaListProjection.rs_lambda_eq D (k := 268435456) (E := 667712494) (L := 530118620)
    (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide) hm
  rw [hn]
  norm_num [N] at hδ ⊢
  exact hδ

#print axioms quarter_safe
#print axioms quarter_answer
#print axioms quarter_lambda
end ProximityGap.IntegerQuadraticQuarterAnswer
