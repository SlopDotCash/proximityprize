/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedCappedList
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenth
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthSource
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsSixteenth

/-! # A weighted Taylor list certificate at rate 1/16

The weights are 11 + 60i on the four initial jets. The product of
these weights pays for all lifts of one solution. The singular part uses
the recursive resultant count, and no numerical optimizer is trusted.
-/
namespace ProximityGap.WeightedBlsSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨67108864, 210474786, 521, 625, 1631, 208, 393788836846, 422827547613926533680⟩

def budget : ℕ := 154000913639666208523186340788989735240

private theorem mult : WeightedPinnedTaylor.multiplicity 3 11 60 = 19541401 := by
  decide +kernel

private theorem guards :
    WeightedPinnedLists.Admissible 3 (2 ^ 30) 210474786 67108864 1631 625 11 60 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Evaluate the rational list charges and compare to the integral ceiling.
private theorem charge :
    WeightedPinnedLists.charge 2 (2 ^ 30) 210474786 67108864 208 1631 625 11 60 ≤
      (budget : ℚ) := by
  norm_num [WeightedPinnedLists.charge, WeightedPinnedTaylor.price,
    WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss,
    mult, PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : WeightedCappedLists.OutputSound profile 11 60 budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    WeightedProfileSixteenth.block, WeightedProfileSixteenthSource.cols,
    WeightedProfileSixteenthSource.surplus, guards, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 863267038 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 863267038 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    863267039 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 863267038 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      863267039 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsSixteenth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 863267039 = 862745374 + 521665 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.WeightedBlsSixteenth
