/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedCappedList
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighth
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthSource
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsEighth

/-! # A weighted Taylor list certificate at rate 1/8

The weights are 17 + 81i on the four initial jets. The product of
these weights pays for all lifts of one solution. The singular part uses
the recursive resultant count, and no numerical optimizer is trusted.
-/
namespace ProximityGap.WeightedBlsEighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨134217728, 316719886, 525, 521, 1238, 173, 252531102164, 271153206722016102071⟩

def budget : ℕ := 153994779314379109405525912441331008189

private theorem mult : WeightedPinnedTaylor.multiplicity 3 17 81 = 77535640 := by
  decide +kernel

private theorem guards :
    WeightedPinnedLists.Admissible 3 (2 ^ 30) 316719886 134217728 1238 521 17 81 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Evaluate the rational list charges and compare to the integral ceiling.
private theorem charge :
    WeightedPinnedLists.charge 2 (2 ^ 30) 316719886 134217728 173 1238 521 17 81 ≤
      (budget : ℚ) := by
  norm_num [WeightedPinnedLists.charge, WeightedPinnedTaylor.price,
    WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss,
    mult, PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : WeightedCappedLists.OutputSound profile 17 81 budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    WeightedProfileEighth.block, WeightedProfileEighthSource.cols,
    WeightedProfileEighthSource.surplus, guards, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 757021938 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 757021938 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    757021939 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 757021938 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      757021939 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsEighth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 757021939 = 756446319 + 575620 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.WeightedBlsEighth
